import HGM.Lorentzian.IntrinsicADE.DilatedLatticeDefs

/-! Pre-dilation sign on integer orbit coordinates. We keep the same ordering of
the two companions. Any subsequent swap of companions is a separate operation. -/

noncomputable section

namespace HGM.Lorentzian

open Polynomial McKeeSmyth.InterlacingData HGM.Core.RootLatticeADE

private def signedPoly (m : ℕ) (P : ℤ[X]) : ℤ[X] :=
  C (if Even m then 1 else -1) * P.comp (-X)

private lemma sign_sq (i : ℕ) : (-1 : ℤ)^i * (-1)^i = 1 := by
  simp [← mul_pow]

private lemma sign_sub (i j : ℕ) (h : j ≤ i) :
    (-1 : ℤ)^i * (-1)^j = (-1)^(i-j) := by
  nth_rw 1 [show i = (i-j)+j by omega]
  rw [pow_add, mul_assoc, sign_sq, mul_one]

private lemma signed_coeff (P : ℤ[X]) (m k : ℕ) (h : k ≤ m) :
    (signedPoly m P).coeff (m-k) = (-1)^k * P.coeff (m-k) := by
  rw [signedPoly, coeff_C_mul, show (-X : ℤ[X]) = C (-1) * X by simp,
    comp_C_mul_X_coeff, ← neg_one_pow_eq_ite, mul_comm (P.coeff _), ← mul_assoc,
    sign_sub m (m-k) (by omega), Nat.sub_sub_self h]

private lemma signed_moment (P Q : ℤ[X]) (m k : ℕ) (hk : k ≤ m) :
    momentSeq (signedPoly m P) (signedPoly m Q) m k = (-1)^k * momentSeq P Q m k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [momentSeq]
    | succ k =>
      rw [momentSeq_succ_le _ _ _ _ hk, momentSeq_succ_le _ _ _ _ hk,
        coeff_sub, coeff_sub, signed_coeff P _ _ hk, signed_coeff Q _ _ hk,
        mul_sub, mul_sub, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
      rw [signed_coeff _ _ _ (by omega), ih _ (by omega) (by omega),
        mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (by omega : t ≤ k+1)]

private lemma signed_gram (P Q : ℤ[X]) (m : ℕ) (i j : Fin m) :
    momentGram (signedPoly m P) (signedPoly m Q) m i j =
      (-1)^i.val * (-1)^j.val * momentGram P Q m i j := by
  unfold momentGram
  rw [signed_moment _ _ _ _ (by omega)]
  by_cases h : j.val ≤ i.val
  · rw [sign_sub _ _ h, show Int.natAbs ((i.val : ℤ)-j.val) = i.val-j.val by omega]
  · rw [mul_comm ((-1 : ℤ)^i.val), sign_sub _ _ (by omega),
      show Int.natAbs ((i.val : ℤ)-j.val) = j.val-i.val by omega]

private def alternate (m : ℕ) : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ) where
  toFun x i := (-1)^i.val * x i
  invFun x i := (-1)^i.val * x i
  left_inv x := by ext i; simp only [← mul_assoc, sign_sq, one_mul]
  right_inv x := by ext i; simp only [← mul_assoc, sign_sq, one_mul]
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' c x := by ext i; exact mul_left_comm _ _ _

/-- Substituting `-X` in both monic polynomials and restoring their leading signs
preserves the integral lattice. The change of coordinates alternates signs. -/
theorem preSign_isometry (P Q : ℤ[X]) (m : ℕ) :
    ∃ e : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ), ∀ x y,
      BZ (momentGram (C (if Even m then 1 else -1) * P.comp (-X))
        (C (if Even m then 1 else -1) * Q.comp (-X)) m) x y =
        BZ (momentGram P Q m) (e x) (e y) := by
  refine ⟨alternate m, fun x y => ?_⟩
  change BZ (momentGram (signedPoly m P) (signedPoly m Q) m) x y = _
  simp only [BZ, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [signed_gram]
  change _ = ((-1)^i.val * x i) * (momentGram P Q m i j * ((-1)^j.val * y j))
  ring

end HGM.Lorentzian
