import HGM.Core.FreeGroups.FreeProductLength

/-! Centralizers of nontrivial elements of a free-product factor. -/

namespace HGM.Core.FreeProduct

open Monoid.CoprodI

variable {ι : Type*} {G : ι → Type*} [∀ i, CommGroup (G i)]

noncomputable section

local instance : DecidableEq ι := Classical.decEq ι
local instance (i : ι) : DecidableEq (G i) := Classical.decEq (G i)

private def single {i} (a : G i) (ha : a ≠ 1) : Monoid.CoprodI.Word G :=
  .cons a .empty (by simp [Monoid.CoprodI.Word.fstIdx]) ha

@[simp] private theorem single_prod {i} (a : G i) (ha : a ≠ 1) :
    (single a ha).prod = Monoid.CoprodI.of a := by
  simp [single]

private theorem not_commute_of_first_ne {i j} (a : G i) (ha : a ≠ 1)
    (m : G j) (tail : Monoid.CoprodI.Word G) (hfirst : tail.fstIdx ≠ some j)
    (hm : m ≠ 1) (hij : i ≠ j) :
    ¬ Commute (Monoid.CoprodI.of a)
      (Monoid.CoprodI.Word.cons m tail hfirst hm).prod := by
  let w := Monoid.CoprodI.Word.cons m tail hfirst hm
  have hwa : w.fstIdx ≠ some i := by simpa [w] using Ne.symm hij
  have wn : w.toList ≠ [] := by simp [w, Monoid.CoprodI.Word.cons]
  let z := w.toList.getLast wn
  have hz : w.toList.getLast? = some z := List.getLast?_eq_some_getLast wn
  intro hcomm
  have hcomm' : Monoid.CoprodI.of a * w.prod = w.prod * Monoid.CoprodI.of a := hcomm.eq
  by_cases hzi : z.1 = i
  · have hl : syllableLength (Monoid.CoprodI.of a * w.prod) = 1 + w.toList.length := by
      rw [← Monoid.CoprodI.Word.prod_cons i a w ha hwa, syllableLength_prod]
      simp [Nat.add_comm]
    have hr := syllableLength_mul_lt_of_boundary_eq w (single a ha) z ⟨i, a⟩ hz
      (by simp [single, Monoid.CoprodI.Word.cons]) hzi
    rw [single_prod, ← hcomm', hl] at hr
    simp only [single, Monoid.CoprodI.Word.cons_toList, Monoid.CoprodI.Word.empty_toList,
      List.length_cons, List.length_nil] at hr
    omega
  · have hchain : (w.toList ++ (single a ha).toList).IsChain (fun a b => a.1 ≠ b.1) := by
      refine w.chain_ne.append (single a ha).chain_ne ?_
      intro x hx y hy
      have hx' : x = z := by
        have hx'' : z = x := by simpa only [hz, Option.mem_some_iff] using hx
        exact hx''.symm
      have hy' : y = ⟨i, a⟩ := by
        have hy'' : (⟨i, a⟩ : Σ i, G i) = y := by
          simpa [single, Monoid.CoprodI.Word.cons] using hy
        exact hy''.symm
      simpa [hx', hy'] using hzi
    have he : Monoid.CoprodI.Word.cons a w hwa ha = Word.appendReduced w (single a ha) hchain := by
      apply Monoid.CoprodI.Word.equiv.symm.injective
      change (Monoid.CoprodI.Word.cons a w hwa ha).prod =
        (Word.appendReduced w (single a ha) hchain).prod
      simpa only [Monoid.CoprodI.Word.prod_cons, Word.appendReduced_prod, single_prod] using hcomm'
    have hh := congrArg (fun v : Monoid.CoprodI.Word G => v.toList.head?.map Sigma.fst) he
    have hij' : i = j := by
      simpa [w, Word.appendReduced, Monoid.CoprodI.Word.cons] using hh
    exact hij hij'

/-- A word commuting with a nontrivial element of a factor belongs to that factor. -/
theorem exists_of_commute_of {i} (a : G i) (ha : a ≠ 1) (g : Monoid.CoprodI G)
    (hg : Commute (Monoid.CoprodI.of a) g) :
    ∃ b : G i, Monoid.CoprodI.of b = g := by
  classical
  suffices haux : ∀ (w : Monoid.CoprodI.Word G),
      Commute (Monoid.CoprodI.of a) w.prod → ∃ b : G i, Monoid.CoprodI.of b = w.prod by
    simpa using haux (Monoid.CoprodI.Word.equiv g) (by simpa using hg)
  intro w hc
  induction w using Monoid.CoprodI.Word.consRecOn with
  | empty => exact ⟨1, by simp⟩
  | cons j m tail hfirst hm ih =>
    by_cases hji : j = i
    · subst j
      have hmul : Commute (Monoid.CoprodI.of a) (Monoid.CoprodI.of m * tail.prod) := by
        simpa using hc
      have ham : Commute (Monoid.CoprodI.of a) (Monoid.CoprodI.of m) := by
        change Monoid.CoprodI.of a * Monoid.CoprodI.of m =
          Monoid.CoprodI.of m * Monoid.CoprodI.of a
        rw [← map_mul, ← map_mul, mul_comm a m]
      have htail : Commute (Monoid.CoprodI.of a) tail.prod := by
        change Monoid.CoprodI.of a * tail.prod = tail.prod * Monoid.CoprodI.of a
        apply mul_left_cancel (a := Monoid.CoprodI.of m)
        calc
          Monoid.CoprodI.of m * (Monoid.CoprodI.of a * tail.prod) =
              Monoid.CoprodI.of a * (Monoid.CoprodI.of m * tail.prod) := ham.symm.left_comm _
          _ = (Monoid.CoprodI.of m * tail.prod) * Monoid.CoprodI.of a := hmul.eq
          _ = Monoid.CoprodI.of m * (tail.prod * Monoid.CoprodI.of a) := mul_assoc _ _ _
      induction tail using Monoid.CoprodI.Word.consRecOn with
      | empty => exact ⟨m, by simp⟩
      | cons k n rest hrest hn ihrest =>
        have hki : i ≠ k := by
          intro hik
          apply hfirst
          simp [hik]
        exact False.elim (not_commute_of_first_ne a ha n rest hrest hn hki htail)
    · exact False.elim (not_commute_of_first_ne a ha m tail hfirst hm (Ne.symm hji) hc)

end

end HGM.Core.FreeProduct
