import HGM.Core.Lattices.RootLatticeADE
import HGM.Lorentzian.Classification.Basic

/-!
# The integral lattice of a generic A seed

Translation by `j` on `m + 1` vertices is cyclic by coprimality. Deleting
the last of its edge differences gives a basis of the zero-sum lattice.
-/

noncomputable section

namespace HGM.Lorentzian

open HGM.Core.RootLatticeADE Classification
open scoped BigOperators

/-- Toeplitz Gram matrix of the first `m` cyclic translates of `e₀ - eⱼ`. -/
def genericAGram (m j : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i k =>
  let d := Int.natAbs ((i.val : ℤ) - k.val)
  if d = 0 then 2 else -(if d = j then 1 else 0) - (if d = m + 1 - j then 1 else 0)

private def differenceA {m : ℕ} (x y : Fin (m + 1)) : AM_lat m :=
  ⟨Pi.single x 1 - Pi.single y 1, by
    change ∑ t, (Pi.single x 1 - Pi.single y 1 : Fin (m + 1) → ℤ) t = 0
    simp [Finset.sum_sub_distrib, Pi.single_apply]⟩

/-- Edge at vertex `i` of the directed cycle with step `j`. -/
def genericAEdge (m j : ℕ) (i : Fin (m + 1)) : AM_lat m :=
  differenceA i (i + Fin.ofNat (m + 1) j)

private lemma genericAEdge_sum (m j : ℕ) :
    ∑ i, genericAEdge m j i = 0 := by
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_zero, genericAEdge, differenceA,
    Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr
    (Equiv.sum_comp (Equiv.addRight (Fin.ofNat (m + 1) j))
      (fun i : Fin (m + 1) => (Pi.single i 1 : Fin (m + 1) → ℤ))).symm

/-- Orbit coordinates in the zero-sum lattice. -/
def genericAMap (m j : ℕ) : (Fin m → ℤ) →ₗ[ℤ] AM_lat m where
  toFun c := ∑ i, c i • genericAEdge m j i.castSucc
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

lemma genericAMap_single (m j : ℕ) (i : Fin m) :
    genericAMap m j (Pi.single i 1) = genericAEdge m j i.castSucc := by
  simp [genericAMap, Pi.single_apply]

private lemma step_surjective {m j : ℕ} (hj : Nat.Coprime j (m + 1)) :
    Function.Surjective (fun x : Fin (m + 1) => Fin.ofNat (m + 1) (x.val * j)) := by
  apply Finite.surjective_of_injective
  intro x y h
  have hmod : Nat.ModEq (m + 1) (x.val * j) (y.val * j) := congrArg Fin.val h
  exact Fin.ext ((Nat.ModEq.cancel_right_of_coprime hj.symm hmod).eq_of_lt_of_lt x.isLt y.isLt)

/-- The first `m` edge differences generate the entire integral zero-sum lattice. -/
theorem genericAMap_surjective {m j : ℕ} (hj : Nat.Coprime j (m + 1)) :
    Function.Surjective (genericAMap m j) := by
  let S := (genericAMap m j).range
  have hfirst (i : Fin m) : genericAEdge m j i.castSucc ∈ S :=
    ⟨Pi.single i 1, genericAMap_single m j i⟩
  have hall (x : Fin (m + 1)) : genericAEdge m j x ∈ S := by
    refine Fin.lastCases ?_ hfirst x
    have hsum := genericAEdge_sum m j
    rw [Fin.sum_univ_castSucc] at hsum
    rw [eq_neg_of_add_eq_zero_right hsum]
    exact S.neg_mem (S.sum_mem fun i _ => hfirst i)
  have hwalk (n : ℕ) : differenceA 0 (Fin.ofNat (m + 1) (n * j)) ∈ S := by
    induction n with
    | zero =>
      have heq : differenceA (0 : Fin (m + 1)) 0 = 0 := Subtype.ext (sub_self _)
      simpa only [zero_mul, Fin.ofNat_zero, heq] using S.zero_mem
    | succ n ih =>
      have hstep : Fin.ofNat (m + 1) ((n + 1) * j) =
          Fin.ofNat (m + 1) (n * j) + Fin.ofNat (m + 1) j := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mul, Nat.one_mul, ← Nat.add_mod]
      rw [hstep]
      have heq (x : Fin (m + 1)) : differenceA 0 (x + Fin.ofNat (m + 1) j) =
          differenceA 0 x + genericAEdge m j x := by
        apply Subtype.ext
        exact (sub_add_sub_cancel _ _ _).symm
      rw [heq]
      exact S.add_mem ih (hall _)
  have hvertex (x : Fin (m + 1)) : differenceA 0 x ∈ S := by
    obtain ⟨n, rfl⟩ := step_surjective hj x
    exact hwalk n.val
  have hroot (i : Fin m) : AM_root m i ∈ S := by
    have heq : AM_root m i = differenceA 0 i.succ - differenceA 0 i.castSucc := by
      apply Subtype.ext
      simp only [AM_root, differenceA, Submodule.coe_sub]
      abel
    rw [heq]
    exact S.sub_mem (hvertex _) (hvertex _)
  intro x
  obtain ⟨c, rfl⟩ := (AM_root_basis m).surjective x
  change ∑ i, c i • AM_root m i ∈ S
  exact S.sum_mem fun i _ => S.smul_mem _ (hroot i)

private lemma edge_dot_ordered {m j : ℕ} (hj : 0 < j) (hj' : j < m + 1)
    (i k : Fin m) (hik : i.val ≤ k.val) :
    stdDot (genericAEdge m j i.castSucc).val (genericAEdge m j k.castSucc).val =
      genericAGram m j i k := by
  let a := Fin.ofNat (m + 1) j
  have ha : a.val = j := Nat.mod_eq_of_lt hj'
  have h₁ : i.castSucc + a = k.castSucc ↔ k.val - i.val = j := by
    rw [Fin.ext_iff, Fin.val_add_eq_ite, ha]
    simp only [Fin.val_castSucc]
    split_ifs <;> omega
  have h₂ : i.castSucc = k.castSucc + a ↔ k.val - i.val = m + 1 - j := by
    rw [Fin.ext_iff, Fin.val_add_eq_ite, ha]
    simp only [Fin.val_castSucc]
    split_ifs <;> omega
  have hd : Int.natAbs ((i.val : ℤ) - k.val) = k.val - i.val := by omega
  change stdDot (Pi.single i.castSucc 1 - Pi.single (i.castSucc + a) 1)
    (Pi.single k.castSucc 1 - Pi.single (k.castSucc + a) 1) = _
  rw [stdDot_diff_single]
  simp only [add_left_inj, h₁, h₂, genericAGram, hd, Fin.castSucc_inj]
  by_cases he : i = k
  · subst k
    simp [show 0 ≠ j by omega, show 0 ≠ m + 1 - j by omega]
  · have hd' : k.val - i.val ≠ 0 := by omega
    simp only [he, hd', if_false]
    ring

lemma genericAEdge_dot {m j : ℕ} (hj : 0 < j) (hj' : j < m + 1) (i k : Fin m) :
    stdDot (genericAEdge m j i.castSucc).val (genericAEdge m j k.castSucc).val =
      genericAGram m j i k := by
  rcases le_total i.val k.val with hik | hki
  · exact edge_dot_ordered hj hj' i k hik
  rw [stdDot_symm, edge_dot_ordered hj hj' k i hki]
  have hd : Int.natAbs ((k.val : ℤ) - i.val) = Int.natAbs ((i.val : ℤ) - k.val) := by omega
  simp only [genericAGram, hd]

/-- The integral orbit Gram lattice of the raw A seed is isometric to `A_m`. -/
theorem genericA_lattice {m j : ℕ} (h : (GenericSeed.A m j).Admissible) :
    ∃ Φ : (Fin m → ℤ) ≃ₗ[ℤ] AM_lat m,
      ∀ u v, stdDot (Φ u).val (Φ v).val = BZ (genericAGram m j) u v := by
  obtain ⟨_, hj, hbound, hcop⟩ := h
  have hs := genericAMap_surjective hcop
  have hi := IsNoetherian.injective_of_surjective_of_injective
    (AM_root_basis m).toLinearMap (genericAMap m j) (AM_root_basis m).injective hs
  refine ⟨LinearEquiv.ofBijective (genericAMap m j) ⟨hi, hs⟩, ?_⟩
  intro u v
  change stdDot (∑ i, u i • genericAEdge m j i.castSucc : AM_lat m).val
    (∑ k, v k • genericAEdge m j k.castSucc : AM_lat m).val = _
  simp only [Submodule.coe_sum, Submodule.coe_smul, stdDot_sum_left, stdDot_smul_left]
  simp only [stdDot_sum_right, stdDot_smul_right, genericAEdge_dot hj (show j < m + 1 by omega),
    BZ, Matrix.mulVec, dotProduct, mul_comm]

end HGM.Lorentzian
