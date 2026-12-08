import HGM.Monoid.Heights.Words
import HGM.Core.Blocks.Triples
import HGM.Core.Signature.UnitCircle

/-! Polynomial preservation in the level-crossing construction. -/

noncomputable section

namespace HGM.Height
open FunctionGroup
open Polynomial

/-- Multiplicative form of the exact completed-letter partition. -/
theorem prod_completed_letters {α M : Type*} [CommMonoid M]
    (direction : α → Bool) (angle : α → ℝ) (f : Bool × ℝ → M) (w : List α)
    (hb : ∀ a ∈ w, 0 < angle a ∧ angle a < Real.pi) :
    (∏ k ∈ chainEdges direction w,
      ((interiorWord (complete (decide (0 ≤ k))
        ((crossings direction k 0 w).map angle))).map f).prod) =
      (w.map (fun a => f (direction a, angle a))).prod :=
  sum_completed_letters direction angle (fun a => Additive.ofMul (f a)) w hb

/-- Products of the extracted angle multiset recover the exponent product. -/
theorem prod_map_toMultiset {α M : Type*} [CommMonoid M]
    (n : α →₀ ℕ) (f : α → M) :
    (n.toMultiset.map f).prod = n.prod (fun a k => f a ^ k) := by
  classical
  rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

/-- The sorted numerator subword recovers exactly the first core polynomial. -/
theorem rootWord_up_product (n m : Angle →₀ ℕ) (hd : DisjointMultiplicities n m) :
    (((rootWord n m).filter (rootDirection n)).map defectFactor).prod =
      defectProduct n := by
  change (((((rootWord n m).filter (rootDirection n)) : Multiset Angle).map defectFactor).prod) = _
  rw [rootWord_up_multiset n m hd, prod_map_toMultiset]
  rfl

/-- The sorted denominator subword recovers exactly the second core polynomial. -/
theorem rootWord_down_product (n m : Angle →₀ ℕ) (hd : DisjointMultiplicities n m) :
    (((rootWord n m).filter (fun θ => !(rootDirection n θ))).map defectFactor).prod =
      defectProduct m := by
  change (((((rootWord n m).filter (fun θ => !(rootDirection n θ))) : Multiset Angle).map defectFactor).prod) = _
  rw [rootWord_down_multiset n m hd, prod_map_toMultiset]
  rfl

/-- The central defect factorization really supplies the disjoint word data. -/
theorem angleMultiplicity_disjoint (p q : HGM.CorePoly)
    (hp : UnitCircle.UnitCircleRoots p.poly) (hq : UnitCircle.UnitCircleRoots q.poly)
    (hcop : IsCoprime p.poly q.poly) :
    DisjointMultiplicities (UnitCircle.angleMultiplicity p hp)
      (UnitCircle.angleMultiplicity q hq) := by
  apply UnitCircle.multiplicities_disjoint
  rw [← UnitCircle.angleMultiplicity_factorization p hp,
    ← UnitCircle.angleMultiplicity_factorization q hq]
  exact hcop

/-- Pair-list realization of a block's first core polynomial. -/
theorem angleBlockOfPairs_p_poly (ps : List (ℝ × ℝ)) (hne : ps ≠ [])
    (hp : ps.Pairwise (fun p q => p.2 < q.1))
    (hb : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ Real.pi) :
    (angleBlockOfPairs ps hne hp hb).p.poly =
      (ps.map (fun p => if p.1 = 0 then 1 else Blocks.rootQuadratic p.1)).prod := by
  rw [Blocks.AngleBlock.p_poly]
  simp only [Blocks.AngleBlock.aDefect_poly]
  change (∏ i : Fin ps.length,
    if (ps.get i).1 = 0 then 1 else Blocks.rootQuadratic (ps.get i).1) = _
  rw [← List.prod_ofFn]
  congr 1
  simpa only [List.ofFn_get] using
    (List.map_ofFn ps.get (fun p => if p.1 = 0 then 1 else Blocks.rootQuadratic p.1)).symm

/-- Pair-list realization of a block's second core polynomial. -/
theorem angleBlockOfPairs_q_poly (ps : List (ℝ × ℝ)) (hne : ps ≠ [])
    (hp : ps.Pairwise (fun p q => p.2 < q.1))
    (hb : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ Real.pi) :
    (angleBlockOfPairs ps hne hp hb).q.poly =
      (ps.map (fun p => if p.2 = Real.pi then 1 else Blocks.rootQuadratic p.2)).prod := by
  rw [Blocks.AngleBlock.q_poly]
  simp only [Blocks.AngleBlock.bDefect_poly]
  change (∏ i : Fin ps.length,
    if (ps.get i).2 = Real.pi then 1 else Blocks.rootQuadratic (ps.get i).2) = _
  rw [← List.prod_ofFn]
  congr 1
  simpa only [List.ofFn_get] using
    (List.map_ofFn ps.get (fun p => if p.2 = Real.pi then 1 else Blocks.rootQuadratic p.2)).symm

/-- Selecting `a` letters in the unpadded word gives the first defect. -/
theorem interiorWord_up_product (ps : List (ℝ × ℝ)) :
    ((interiorWord ps).map (fun l => if l.1 then Blocks.rootQuadratic l.2 else 1)).prod =
      (ps.map (fun p => if p.1 = 0 then 1 else Blocks.rootQuadratic p.1)).prod := by
  induction ps with
  | nil => simp [interiorWord]
  | cons p ps ih =>
    simp only [interiorWord] at ih
    simp only [interiorWord, List.flatMap_cons, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons]
    split_ifs <;> simp_all

/-- Selecting `b` letters in the unpadded word gives the second defect. -/
theorem interiorWord_down_product (ps : List (ℝ × ℝ)) :
    ((interiorWord ps).map (fun l => if l.1 then 1 else Blocks.rootQuadratic l.2)).prod =
      (ps.map (fun p => if p.2 = Real.pi then 1 else Blocks.rootQuadratic p.2)).prod := by
  induction ps with
  | nil => simp [interiorWord]
  | cons p ps ih =>
    simp only [interiorWord] at ih
    simp only [interiorWord, List.flatMap_cons, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons]
    split_ifs <;> simp_all

private theorem prod_map_if {α M : Type*} [Monoid M] (p : α → Bool)
    (f : α → M) (w : List α) :
    (w.map (fun a => if p a then f a else 1)).prod = ((w.filter p).map f).prod := by
  induction w with
  | nil => rfl
  | cons a w ih => cases hp : p a <;> simp [hp, ih]

private theorem rootChain_ne_nil (n m : Angle →₀ ℕ) (k : ℤ)
    (hk : k ∈ chainEdges (rootDirection n) (rootWord n m)) :
    (crossings (rootDirection n) k 0 (rootWord n m)).map Subtype.val ≠ [] := by
  intro hn
  exact ((mem_chainEdges _ _ _).mp hk) (List.map_eq_nil_iff.mp hn)

private theorem rootChain_sorted (n m : Angle →₀ ℕ) (k : ℤ) :
    ((crossings (rootDirection n) k 0 (rootWord n m)).map Subtype.val).Pairwise (· < ·) := by
  exact List.IsChain.pairwise ((List.isChain_map Subtype.val).mpr
    (crossings_strict_angles _ _ _ _ _ (rootWord_sorted n m) (rootWord_angle_color n m)))

private theorem rootChain_interior (n m : Angle →₀ ℕ) (k : ℤ) :
    ∀ θ ∈ (crossings (rootDirection n) k 0 (rootWord n m)).map Subtype.val,
      0 < θ ∧ θ < Real.pi := by
  intro θ hθ
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hθ
  exact a.property

/-- Each constructed block has exactly its chain's numerator roots. -/
theorem rootWordBlock_p_poly (n m : Angle →₀ ℕ) (k : ℤ)
    (hk : k ∈ chainEdges (rootDirection n) (rootWord n m)) :
    (rootWordBlock n m k hk).p.poly =
      ((interiorWord (complete (decide (0 ≤ k))
        ((crossings (rootDirection n) k 0 (rootWord n m)).map Subtype.val))).map
          (fun l => if l.1 then Blocks.rootQuadratic l.2 else 1)).prod := by
  rw [interiorWord_up_product]
  exact angleBlockOfPairs_p_poly _
    (by intro he
        exact rootChain_ne_nil n m k hk ((complete_eq_nil_iff _ _).mp he))
    (complete_pairwise _ (rootChain_sorted n m k))
    (complete_bounds _ (rootChain_sorted n m k) (rootChain_interior n m k))

/-- Each constructed block has exactly its chain's denominator roots. -/
theorem rootWordBlock_q_poly (n m : Angle →₀ ℕ) (k : ℤ)
    (hk : k ∈ chainEdges (rootDirection n) (rootWord n m)) :
    (rootWordBlock n m k hk).q.poly =
      ((interiorWord (complete (decide (0 ≤ k))
        ((crossings (rootDirection n) k 0 (rootWord n m)).map Subtype.val))).map
          (fun l => if l.1 then 1 else Blocks.rootQuadratic l.2)).prod := by
  rw [interiorWord_down_product]
  exact angleBlockOfPairs_q_poly _
    (by intro he
        exact rootChain_ne_nil n m k hk ((complete_eq_nil_iff _ _).mp he))
    (complete_pairwise _ (rootChain_sorted n m k))
    (complete_bounds _ (rootChain_sorted n m k) (rootChain_interior n m k))

/-- The constructed blocks multiply to the exact numerator core polynomial. -/
theorem prod_rootWordBlock_p (n m : Angle →₀ ℕ) (hd : DisjointMultiplicities n m) :
    (∏ k : chainEdges (rootDirection n) (rootWord n m),
      (rootWordBlock n m k k.property).p.poly) = defectProduct n := by
  classical
  simp only [rootWordBlock_p_poly]
  rw [Finset.prod_coe_sort (chainEdges (rootDirection n) (rootWord n m))
    (fun k : ℤ => ((interiorWord (complete (decide (0 ≤ k))
      ((crossings (rootDirection n) k 0 (rootWord n m)).map Subtype.val))).map
      (fun l => if l.1 then Blocks.rootQuadratic l.2 else 1)).prod), prod_completed_letters (rootDirection n) Subtype.val _ _
    (rootWord_interior n m)]
  change ((rootWord n m).map (fun θ => if rootDirection n θ then defectFactor θ else 1)).prod = _
  rw [prod_map_if]
  exact rootWord_up_product n m hd

/-- The constructed blocks multiply to the exact denominator core polynomial. -/
theorem prod_rootWordBlock_q (n m : Angle →₀ ℕ) (hd : DisjointMultiplicities n m) :
    (∏ k : chainEdges (rootDirection n) (rootWord n m),
      (rootWordBlock n m k k.property).q.poly) = defectProduct m := by
  classical
  simp only [rootWordBlock_q_poly]
  rw [Finset.prod_coe_sort (chainEdges (rootDirection n) (rootWord n m))
    (fun k : ℤ => ((interiorWord (complete (decide (0 ≤ k))
      ((crossings (rootDirection n) k 0 (rootWord n m)).map Subtype.val))).map
      (fun l => if l.1 then 1 else Blocks.rootQuadratic l.2)).prod), prod_completed_letters (rootDirection n) Subtype.val _ _
    (rootWord_interior n m)]
  change ((rootWord n m).map (fun θ => if rootDirection n θ then 1 else defectFactor θ)).prod = _
  have heq : (fun θ => if rootDirection n θ then (1 : ℝ[X]) else defectFactor θ) =
      (fun θ => if !(rootDirection n θ) then defectFactor θ else 1) := by
    funext θ
    cases rootDirection n θ <;> rfl
  rw [heq, prod_map_if]
  exact rootWord_down_product n m hd

/-- Completion's first endpoint multiplicity is 1 for an `a` start and 3 for a `b` start. -/
theorem completeAngleBlock_kappa1 (b : Bool) (w : List ℝ) (hne : w ≠ [])
    (hw : w.Pairwise (· < ·))
    (hb : ∀ a ∈ w, 0 < a ∧ a < Real.pi) :
    (completeAngleBlock b w hne hw hb).toTriple.kappa1 = if b then 1 else 3 := by
  rw [Blocks.AngleBlock.toTriple_kappa1]
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons a w =>
    have ha := hb a (by simp)
    cases b <;> cases w <;>
      simp [completeAngleBlock, angleBlockOfPairs, Blocks.AngleBlock.first,
        complete, pairUp, ne_of_gt ha.1]

/-- The first endpoint multiplicity prescribed by the sign of a crossed level. -/
theorem rootWordBlock_kappa1 (n m : Angle →₀ ℕ) (k : ℤ)
    (hk : k ∈ chainEdges (rootDirection n) (rootWord n m)) :
    (rootWordBlock n m k hk).toTriple.kappa1 = if k < 0 then 3 else 1 := by
  have h := completeAngleBlock_kappa1 (decide (0 ≤ k))
    ((crossings (rootDirection n) k 0 (rootWord n m)).map Subtype.val)
  have he : (rootWordBlock n m k hk).toTriple.kappa1 =
      if decide (0 ≤ k) then 1 else 3 := by
    exact h (rootChain_ne_nil n m k hk) (rootChain_sorted n m k) (rootChain_interior n m k)
  by_cases hneg : k < 0
  · simpa [hneg, show ¬ 0 ≤ k by omega] using he
  · simpa [hneg, show 0 ≤ k by omega] using he

/-- The constructed family has exactly the dimension in the word formula. -/
theorem sum_rootWordBlock_dimension (n m : Angle →₀ ℕ)
    (hd : DisjointMultiplicities n m) :
    (∑ k : chainEdges (rootDirection n) (rootWord n m),
      ((rootWordBlock n m k k.property).toTriple.d : ℤ)) =
      (defectProduct n).natDegree + high (rootDirection n) 0 (rootWord n m) -
        3 * low (rootDirection n) 0 (rootWord n m) := by
  classical
  have hdeg : (∑ k : chainEdges (rootDirection n) (rootWord n m),
      ((rootWordBlock n m k k.property).p.poly.natDegree : ℤ)) =
      (defectProduct n).natDegree := by
    rw [← prod_rootWordBlock_p n m hd,
      natDegree_prod_of_monic _ _ (fun (k : chainEdges (rootDirection n) (rootWord n m)) _ =>
        (rootWordBlock n m k k.property).p.monic)]
    simp
  have hkappa : (∑ k : chainEdges (rootDirection n) (rootWord n m),
      ((rootWordBlock n m k k.property).toTriple.kappa1 : ℤ)) =
      high (rootDirection n) 0 (rootWord n m) - 3 * low (rootDirection n) 0 (rootWord n m) := by
    simp only [rootWordBlock_kappa1, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_one]
    rw [Finset.sum_coe_sort (chainEdges (rootDirection n) (rootWord n m))
      (fun k : ℤ => if k < 0 then (3 : ℤ) else 1)]
    exact chain_codefect_sum _ _
  have hdim : ∀ k : chainEdges (rootDirection n) (rootWord n m),
      ((rootWordBlock n m k k.property).toTriple.d : ℤ) =
        ((rootWordBlock n m k k.property).p.poly.natDegree : ℤ) +
        (rootWordBlock n m k k.property).toTriple.kappa1 := by
    intro k
    have h : ((rootWordBlock n m k k.property).toTriple.kappa1 : ℤ) +
        ((rootWordBlock n m k k.property).p.poly.natDegree : ℤ) =
        (rootWordBlock n m k k.property).toTriple.d := by
      exact_mod_cast (rootWordBlock n m k k.property).toTriple.kappa1_add_degree
    omega
  simp only [hdim, Finset.sum_add_distrib, hdeg, hkappa]
  omega

/-- Coprimality of the original defects ensures that the constructed family
has no cross-cancellation between any two blocks. -/
theorem rootWordBlock_cross_coprime (n m : Angle →₀ ℕ)
    (hcop : IsCoprime (defectProduct n) (defectProduct m))
    (i j : chainEdges (rootDirection n) (rootWord n m)) :
    IsCoprime (rootWordBlock n m i i.property).p.poly
      (rootWordBlock n m j j.property).q.poly := by
  classical
  have hd : DisjointMultiplicities n m := UnitCircle.multiplicities_disjoint hcop
  have hp : (rootWordBlock n m i i.property).p.poly ∣ defectProduct n := by
    rw [← prod_rootWordBlock_p n m hd]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hq : (rootWordBlock n m j j.property).q.poly ∣ defectProduct m := by
    rw [← prod_rootWordBlock_q n m hd]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  exact (hcop.of_isCoprime_of_dvd_left hp).of_isCoprime_of_dvd_right hq

/-- The explicit construction has the required blocks, root products, dimension,
and pairwise absence of cross-cancellation. The next bridge identifies the
word extrema here with the spectral height extrema in `def:height`. -/
theorem level_crossing_family (n m : Angle →₀ ℕ)
    (hcop : IsCoprime (defectProduct n) (defectProduct m)) :
    let S := chainEdges (rootDirection n) (rootWord n m)
    let T := fun k : S => (rootWordBlock n m k k.property).toTriple
    (∀ k, Blocks.IsHyperbolicBlock (T k)) ∧
    (∏ k, (T k).p.poly) = defectProduct n ∧
    (∏ k, (T k).q.poly) = defectProduct m ∧
    (∑ k, ((T k).d : ℤ)) =
      (defectProduct n).natDegree + high (rootDirection n) 0 (rootWord n m) -
        3 * low (rootDirection n) 0 (rootWord n m) ∧
    (∀ i j, IsCoprime (T i).p.poly (T j).q.poly) ∧
    (Fintype.card S : ℤ) = high (rootDirection n) 0 (rootWord n m) -
      low (rootDirection n) 0 (rootWord n m) := by
  classical
  dsimp only
  have hd : DisjointMultiplicities n m := UnitCircle.multiplicities_disjoint hcop
  refine ⟨fun k => Blocks.AngleBlock.toTriple_isHyperbolicBlock _,
    prod_rootWordBlock_p n m hd, prod_rootWordBlock_q n m hd,
    sum_rootWordBlock_dimension n m hd, rootWordBlock_cross_coprime n m hcop, ?_⟩
  simpa using chainEdges_card (rootDirection n) (rootWord n m)

end HGM.Height
