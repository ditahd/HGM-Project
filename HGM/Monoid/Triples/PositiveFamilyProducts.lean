import HGM.Monoid.Products.TripleProductsPositive
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Grouping finite positive families without cancellation

The level-crossing family can be split into its first block and all its
remaining blocks.  Positivity and both opposite-color coprimality
conditions are proved through the grouping.
-/

noncomputable section
open scoped BigOperators

namespace HGM.Triple

/-- A nonempty finite family with pairwise opposite-color coprimality
has an actual positive product with exactly the original defects and
sum of dimensions. -/
theorem positive_finset_product {ι : Type*} (B : ι → HGM.Triple) (s : Finset ι) :
    s.Nonempty → (∀ i ∈ s, (B i).PositiveAdmissible) →
      (∀ i ∈ s, ∀ j ∈ s, IsCoprime (B i).p.poly (B j).q.poly) →
        ∃ V : HGM.Triple, V.PositiveAdmissible ∧
          V.p.poly = ∏ i ∈ s, (B i).p.poly ∧
          V.q.poly = ∏ i ∈ s, (B i).q.poly ∧ V.d = ∑ i ∈ s, (B i).d := by
  classical
  induction s using Finset.induction_on with
  | empty => intro hs; exact False.elim (Finset.not_nonempty_empty hs)
  | @insert i s hi ih =>
    intro _ hpos hcross
    by_cases hs : s.Nonempty
    · obtain ⟨V,hV,hVp,hVq,hVd⟩ := ih hs
        (fun j hj => hpos j (Finset.mem_insert_of_mem hj))
        (fun j hj k hk => hcross j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
      have hpq : IsCoprime (B i).p.poly V.q.poly := by
        rw [hVq]
        exact IsCoprime.prod_right (fun j hj => hcross i (Finset.mem_insert_self _ _)
          j (Finset.mem_insert_of_mem hj))
      have hqp : IsCoprime V.p.poly (B i).q.poly := by
        rw [hVp]
        exact IsCoprime.prod_left (fun j hj => hcross j (Finset.mem_insert_of_mem hj)
          i (Finset.mem_insert_self _ _))
      have heq := (B i).product_eq_productNoCancellation V hpq hqp
      refine ⟨(B i).product V, (B i).product_positiveAdmissible V
        (hpos i (Finset.mem_insert_self _ _)) hV, ?_, ?_, ?_⟩
      · rw [heq]
        change (B i).p.poly * V.p.poly = _
        rw [Finset.prod_insert hi,hVp]
      · rw [heq]
        change (B i).q.poly * V.q.poly = _
        rw [Finset.prod_insert hi,hVq]
      · rw [heq]
        change (B i).d + V.d = _
        rw [Finset.sum_insert hi,hVd]
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      exact ⟨B i, hpos i (by simp), by simp, by simp, by simp⟩

/-- Grouping one factor and the nonempty remaining family produces an
actual binary no-cancellation product. -/
theorem positive_fintype_product_split {ι : Type*} [Fintype ι]
    (B : ι → HGM.Triple) (hpos : ∀ i, (B i).PositiveAdmissible)
    (hcross : ∀ i j, IsCoprime (B i).p.poly (B j).q.poly)
    (hcard : 2 ≤ Fintype.card ι) :
    ∃ A C : HGM.Triple, A.PositiveAdmissible ∧ C.PositiveAdmissible ∧
      IsCoprime A.p.poly C.q.poly ∧ IsCoprime C.p.poly A.q.poly ∧
      (A.product C).p.poly = ∏ i, (B i).p.poly ∧
      (A.product C).q.poly = ∏ i, (B i).q.poly ∧
      (A.product C).d = ∑ i, (B i).d := by
  classical
  have hs : (Finset.univ : Finset ι).Nonempty := by
    apply Finset.card_pos.mp
    simpa only [Finset.card_univ] using (by omega : 0 < Fintype.card ι)
  obtain ⟨i,hi⟩ := hs
  have hrest : (Finset.univ.erase i : Finset ι).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hi,Finset.card_univ]
    omega
  obtain ⟨C,hC,hCp,hCq,hCd⟩ := positive_finset_product B (Finset.univ.erase i) hrest
    (fun j _ => hpos j) (fun j _ k _ => hcross j k)
  have hpq : IsCoprime (B i).p.poly C.q.poly := by
    rw [hCq]
    exact IsCoprime.prod_right (fun j _ => hcross i j)
  have hqp : IsCoprime C.p.poly (B i).q.poly := by
    rw [hCp]
    exact IsCoprime.prod_left (fun j _ => hcross j i)
  have heq := (B i).product_eq_productNoCancellation C hpq hqp
  refine ⟨B i,C,hpos i,hC,hpq,hqp,?_,?_,?_⟩
  · rw [heq]
    change (B i).p.poly*C.p.poly = _
    rw [hCp]
    exact Finset.mul_prod_erase Finset.univ (fun j => (B j).p.poly) hi
  · rw [heq]
    change (B i).q.poly*C.q.poly = _
    rw [hCq]
    exact Finset.mul_prod_erase Finset.univ (fun j => (B j).q.poly) hi
  · rw [heq]
    change (B i).d+C.d = _
    rw [hCd]
    exact Finset.add_sum_erase Finset.univ (fun j => (B j).d) hi

end HGM.Triple
