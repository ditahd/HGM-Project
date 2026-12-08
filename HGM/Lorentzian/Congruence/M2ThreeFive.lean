import HGM.Core.Hyperbolic.CoxeterTits
import HGM.Core.Hyperbolic.CollarThinness
import HGM.Lorentzian.Classification.PolynomialModel
import HGM.Lorentzian.Classification.Families
import HGM.Lorentzian.RationalCore.SignedCycle
import HGM.Lorentzian.CuspData.LowRankWalls

/-!
# Unconditional Thinness of `M_2(3, 5)` via the 24-Cell Honeycomb `[3, 4, 3, 4]`

This module proves unconditionally that the exceptional degree-5 Fuchs--Meiri--Sarnak
hypergeometric monodromy group `M_2(3, 5)` (`f = (x - 1)^3 Φ_3`, `g = (x + 1) Φ_8`) is thin:

1. **Hurwitz model (`L_W = ℤ ⊕ ℋ`)**: Working in the `ℤ`-basis `bW` of `L_W`, the Gram matrix
   `G_W` represents `q(t; h) = 4t^2 - 2|h|^2`, `L_0 = ℤ[X]e ⊂ L_W` has index 2, and the
   intertwining matrix `M_orb_W` conjugates `X`, `U = -J` to the cyclic companion orbit matrices.
2. **Embedding `Γ = ⟨X, J⟩ ⊂ W = [3, 4, 3, 4]`**: Explicit length-10 words show
   `X ∈ W(F_4) = W_{0,1,2,3}` and `J ∈ W(B_3) × ⟨s_4⟩ = W_{0,1,2,4}`.
3. **Parabolic wall-crossing & mod-4 short-mirror obstruction**: The short root
   `-v = 3a_0 + 7a_1 + 9a_2 + 5a_3 + a_4 ∈ W · a_2` has a 48-element signed `Γ`-orbit in
   `L_W / 4 L_W` disjoint from all 24 short roots at `O` (`t = 0`, `q = -2`). By Tits's sign
   theorem (`HGM.Core.CoxeterTits.geomRep_posRoot_or_negRoot`) and the parabolic support lemma
   (`parabolic_support_of_pos_neg`), `γ⁻¹ (-v) ∈ Φ^+(W)` for every `γ ∈ Γ`.
4. **Collar thinness**: Evaluating at the explicit integer chamber point `e₀ = (10; 7,4,2,3)` gives
   `q(γ e₀, v) > 0` for all `γ ∈ Γ`, while `±Γ` avoids the open future hemisphere
   `U = {0 < t ∧ q(·, v) < 0}` meeting the future null cone at `y = (3; -2,1,2,-3)`. Applying
   `HGM.Core.CollarThinness.orbit_avoids_collar_index_eq_zero` yields `[O(Q)(ℤ) : ⟨A, B⟩] = ∞`.
-/

namespace HGM.Lorentzian

open Polynomial Matrix
open scoped BigOperators

section M2ThreeFiveData

/-- Gram matrix `G_W` of `q(t; h) = 4t^2 - 2|h|^2` in the Hurwitz `ℤ`-basis `bW` of `L_W = ℤ ⊕ ℋ`:
`b_0 = (1;0), b_1 = (0;1,0,0,0), b_2 = (0;0,1,0,0), b_3 = (0;0,0,1,0), b_4 = (0;½,½,½,½)`. -/
def m2_G_W : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![4,  0,  0,  0,  0],
     ![0, -2,  0,  0, -1],
     ![0,  0, -2,  0, -1],
     ![0,  0,  0, -2, -1],
     ![0, -1, -1, -1, -2] ]

/-- Negacyclic shift `X(t; h₀,h₁,h₂,h₃) = (t; -h₃,h₀,h₁,h₂)` in `bW`-coordinates. -/
def m2_X_W : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![1, 0, 0,  0,  0],
     ![0, 0, 0, -1, -1],
     ![0, 1, 0, -1,  0],
     ![0, 0, 1, -1,  0],
     ![0, 0, 0,  2,  1] ]

/-- Inverse `X⁻¹` in `bW`-coordinates. -/
def m2_X_W_inv : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![1,  0, 0, 0,  0],
     ![0,  1, 1, 0,  1],
     ![0,  1, 0, 1,  1],
     ![0,  1, 0, 0,  1],
     ![0, -2, 0, 0, -1] ]

/-- Cartan point-reflection `J(v) = -v + q(e, v) e` in `bW`-coordinates. -/
def m2_J_W : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![3, -1, -1, -1, -2],
     ![0, -1,  0,  0,  0],
     ![0,  0, -1,  0,  0],
     ![0,  0,  0, -1,  0],
     ![4, -1, -1, -1, -3] ]

/-- The five simple reflection matrices of `[3, 4, 3, 4]` in `bW`-coordinates. -/
def m2_S_W : Fin 5 → Matrix (Fin 5) (Fin 5) ℤ
  | ⟨0, _⟩ => ![ ![1, 0,  0, 0, 0],
                 ![0, 1, -1, 0, 0],
                 ![0, 0, -1, 0, 0],
                 ![0, 0, -1, 1, 0],
                 ![0, 0,  2, 0, 1] ]
  | ⟨1, _⟩ => ![ ![1, 0, 0,  0, 0],
                 ![0, 1, 0, -1, 0],
                 ![0, 0, 1, -1, 0],
                 ![0, 0, 0, -1, 0],
                 ![0, 0, 0,  2, 1] ]
  | ⟨2, _⟩ => ![ ![1,  0,  0,  0, 0],
                 ![0,  0,  1, -1, 0],
                 ![0,  0,  1,  0, 0],
                 ![0, -1,  1,  0, 0],
                 ![0,  1, -1,  1, 1] ]
  | ⟨3, _⟩ => ![ ![1, 0,  0,  0, 0],
                 ![0, 0,  1,  1, 1],
                 ![0, 0,  1,  0, 0],
                 ![0, 0,  0,  1, 0],
                 ![0, 1, -1, -1, 0] ]
  | ⟨4, _⟩ => ![ ![3, -1, -1, -1, -2],
                 ![0,  1,  0,  0,  0],
                 ![0,  0,  1,  0,  0],
                 ![0,  0,  0,  1,  0],
                 ![4, -2, -2, -2, -3] ]

/-- The five simple roots `a_0, …, a_4` of `[3, 4, 3, 4]` in `bW`-coordinates. -/
def m2_a_W : Fin 5 → Fin 5 → ℤ
  | ⟨0, _⟩ => ![0,  1,  2,  1, -2]
  | ⟨1, _⟩ => ![0, -1, -1, -2,  2]
  | ⟨2, _⟩ => ![0,  1,  0,  1, -1]
  | ⟨3, _⟩ => ![0, -1,  0,  0,  1]
  | ⟨4, _⟩ => ![-1, 0,  0,  0, -2]

/-- Matrix whose columns are `a_0, …, a_4` in `bW`-coordinates, and `2 * A_W⁻¹`. -/
def m2_A_W : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => m2_a_W j i

def m2_A_W_inv2 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![-4, 2, 2, 0, 2],
     ![-8, 4, 2, 0, 4],
     ![-12, 6, 2, 2, 6],
     ![-8, 2, 2, 2, 4],
     ![-2, 0, 0, 0, 0] ]

/-- Matrix whose columns are the cyclic `X`-orbit `e, Xe, X²e, X³e, X⁴e` in `bW`-coordinates,
together with `2 * M_orb_W⁻¹`. -/
def m2_M_orb_W : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![1,  1,  1,  1,  1],
     ![0, -1, -1, -1,  0],
     ![0,  0, -1, -1,  0],
     ![0,  0,  0, -1,  0],
     ![1,  1,  1,  1, -1] ]

def m2_M_orb_W_inv2 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![1,  2,  0,  0,  1],
     ![0, -2,  2,  0,  0],
     ![0,  0, -2,  2,  0],
     ![0,  0,  0, -2,  0],
     ![1,  0,  0,  0, -1] ]

/-- Short mirror normal `v = (1; -1, 0, 1, -1)` in `bW`-coordinates. -/
def m2_v_W : Fin 5 → ℤ := ![1, 0, 1, 2, -2]

/-- Open chamber point `e₀ = (10; 7, 4, 2, 3)` in `bW`-coordinates. -/
def m2_e0_W : Fin 5 → ℤ := ![10, 4, 1, -1, 6]

/-- Future null vector `y = (3; -2, 1, 2, -3)` with `q(y) = 0` and `q(y, v) = -2 < 0`. -/
def m2_y_null_W : Fin 5 → ℤ := ![3, 1, 4, 5, -6]

/-- Explicit 48-element signed `Γ`-orbit of `-v` in `L_W / 4 L_W ≅ (ZMod 4)^5`. -/
def m2_orb4_list : List (Fin 5 → ZMod 4) :=
  [ ![0, 0, 1, 2, 1], ![0, 0, 2, 1, 1], ![0, 0, 2, 3, 3], ![0, 0, 3, 2, 3],
    ![0, 1, 0, 2, 1], ![0, 1, 2, 3, 1], ![0, 1, 3, 1, 1], ![0, 1, 3, 2, 1],
    ![0, 2, 0, 2, 1], ![0, 2, 0, 2, 3], ![0, 2, 1, 3, 1], ![0, 2, 3, 1, 3],
    ![0, 3, 0, 2, 3], ![0, 3, 1, 2, 3], ![0, 3, 1, 3, 3], ![0, 3, 2, 1, 3],
    ![1, 0, 1, 2, 2], ![1, 0, 2, 1, 2], ![1, 0, 2, 3, 2], ![1, 0, 3, 2, 2],
    ![1, 1, 0, 2, 2], ![1, 1, 3, 1, 0], ![1, 3, 0, 2, 2], ![1, 3, 1, 3, 0],
    ![2, 0, 1, 2, 1], ![2, 0, 2, 1, 1], ![2, 0, 2, 3, 3], ![2, 0, 3, 2, 3],
    ![2, 1, 0, 2, 1], ![2, 1, 2, 3, 1], ![2, 1, 3, 1, 1], ![2, 1, 3, 2, 1],
    ![2, 2, 0, 2, 1], ![2, 2, 0, 2, 3], ![2, 2, 1, 3, 1], ![2, 2, 3, 1, 3],
    ![2, 3, 0, 2, 3], ![2, 3, 1, 2, 3], ![2, 3, 1, 3, 3], ![2, 3, 2, 1, 3],
    ![3, 0, 1, 2, 2], ![3, 0, 2, 1, 2], ![3, 0, 2, 3, 2], ![3, 0, 3, 2, 2],
    ![3, 1, 0, 2, 2], ![3, 1, 3, 1, 0], ![3, 3, 0, 2, 2], ![3, 3, 1, 3, 0] ]

def m2_X_W4 : Matrix (Fin 5) (Fin 5) (ZMod 4) := m2_X_W.map (Int.castRingHom (ZMod 4))
def m2_X_W4_inv : Matrix (Fin 5) (Fin 5) (ZMod 4) := m2_X_W_inv.map (Int.castRingHom (ZMod 4))
def m2_J_W4 : Matrix (Fin 5) (Fin 5) (ZMod 4) := m2_J_W.map (Int.castRingHom (ZMod 4))

/-- A bounded index into the displayed orbit, avoiding repeated list searches. -/
private def m2_orb4_entry (i : Fin 48) : Fin 5 → ZMod 4 :=
  m2_orb4_list.get ⟨i.val, by change i.val < 48; exact i.isLt⟩

private def m2_orb4_X_index : Fin 48 → Fin 48 :=
  ![5, 11, 10, 15, 7, 2, 9, 6, 4, 12, 3, 0, 13, 14, 8, 1, 18, 21, 23, 17, 19, 22, 16, 20, 29, 35, 34, 39, 31, 26, 33, 30, 28, 36, 27, 24, 37, 38, 32, 25, 42, 45, 47, 41, 43, 46, 40, 44]

private theorem m2_orb4_X_entry (i : Fin 48) :
    m2_X_W4.mulVec (m2_orb4_entry i) = m2_orb4_entry (m2_orb4_X_index i) := by
  ext j
  exact (by decide +kernel : ∀ i : Fin 48, ∀ j : Fin 5,
    (m2_X_W4.mulVec (m2_orb4_entry i)) j =
      m2_orb4_entry (m2_orb4_X_index i) j) i j

private def m2_orb4_Xinv_index : Fin 48 → Fin 48 :=
  ![11, 15, 5, 10, 8, 0, 7, 4, 14, 6, 2, 1, 9, 12, 13, 3, 22, 19, 16, 20, 23, 17, 21, 18, 35, 39, 29, 34, 32, 24, 31, 28, 38, 30, 26, 25, 33, 36, 37, 27, 46, 43, 40, 44, 47, 41, 45, 42]

private theorem m2_orb4_Xinv_entry (i : Fin 48) :
    m2_X_W4_inv.mulVec (m2_orb4_entry i) = m2_orb4_entry (m2_orb4_Xinv_index i) := by
  ext j
  exact (by decide +kernel : ∀ i : Fin 48, ∀ j : Fin 5,
    (m2_X_W4_inv.mulVec (m2_orb4_entry i)) j =
      m2_orb4_entry (m2_orb4_Xinv_index i) j) i j

private def m2_orb4_J_index : Fin 48 → Fin 48 :=
  ![43, 42, 17, 16, 46, 15, 23, 13, 32, 33, 11, 10, 20, 7, 45, 5, 3, 2, 25, 24, 12, 38, 28, 6, 19, 18, 41, 40, 22, 39, 47, 37, 8, 9, 35, 34, 44, 31, 21, 29, 27, 26, 1, 0, 36, 14, 4, 30]

private theorem m2_orb4_J_entry (i : Fin 48) :
    m2_J_W4.mulVec (m2_orb4_entry i) = m2_orb4_entry (m2_orb4_J_index i) := by
  ext j
  exact (by decide +kernel : ∀ i : Fin 48, ∀ j : Fin 5,
    (m2_J_W4.mulVec (m2_orb4_entry i)) j =
      m2_orb4_entry (m2_orb4_J_index i) j) i j

private theorem m2_orb4_entry_mem (i : Fin 48) : m2_orb4_entry i ∈ m2_orb4_list :=
  List.get_mem _ _

private theorem m2_orb4_closed_bool :
    ((fun i => ((-m2_v_W i : ℤ) : ZMod 4)) ∈ m2_orb4_list) ∧
    (∀ u ∈ m2_orb4_list,
      m2_X_W4.mulVec u ∈ m2_orb4_list ∧
      m2_X_W4_inv.mulVec u ∈ m2_orb4_list ∧
      m2_J_W4.mulVec u ∈ m2_orb4_list) := by
  refine ⟨?_, ?_⟩
  · have he : (fun i => ((-m2_v_W i : ℤ) : ZMod 4)) = m2_orb4_entry 43 := by
      ext i
      exact (by decide +kernel : ∀ j : Fin 5,
        ((-m2_v_W j : ℤ) : ZMod 4) = m2_orb4_entry 43 j) i
    rw [he]
    exact m2_orb4_entry_mem _
  · intro u hu
    rcases List.mem_iff_get.mp hu with ⟨i, rfl⟩
    let k : Fin 48 := ⟨i.val, by change i.val < m2_orb4_list.length; exact i.isLt⟩
    change m2_X_W4.mulVec (m2_orb4_entry k) ∈ m2_orb4_list ∧
      m2_X_W4_inv.mulVec (m2_orb4_entry k) ∈ m2_orb4_list ∧
      m2_J_W4.mulVec (m2_orb4_entry k) ∈ m2_orb4_list
    rw [m2_orb4_X_entry, m2_orb4_Xinv_entry, m2_orb4_J_entry]
    exact ⟨m2_orb4_entry_mem _, m2_orb4_entry_mem _, m2_orb4_entry_mem _⟩

/-- No element of `m2_orb4_list` with `u 0 = 0` can arise from a short root at `O`
(`u 4 ∈ {0, 2}` is absent; for `u 4 = 1`, some `u 1, u 2, u 3 ∉ {0, 3}`;
for `u 4 = 3`, some `u 1, u 2, u 3 ∉ {0, 1}`). -/
private theorem m2_orb4_no_short_O_mod4 :
    ∀ u ∈ m2_orb4_list, u 0 = 0 →
      (u 4 = 1 ∧ (u 1 ≠ 0 ∧ u 1 ≠ 3 ∨ u 2 ≠ 0 ∧ u 2 ≠ 3 ∨ u 3 ≠ 0 ∧ u 3 ≠ 3)) ∨
      (u 4 = 3 ∧ (u 1 ≠ 0 ∧ u 1 ≠ 1 ∨ u 2 ≠ 0 ∧ u 2 ≠ 1 ∨ u 3 ≠ 0 ∧ u 3 ≠ 1)) := by
  have hshort : m2_orb4_list.all (fun u => decide (u 0 = 0 →
      (u 4 = 1 ∧ (u 1 ≠ 0 ∧ u 1 ≠ 3 ∨ u 2 ≠ 0 ∧ u 2 ≠ 3 ∨ u 3 ≠ 0 ∧ u 3 ≠ 3)) ∨
      (u 4 = 3 ∧ (u 1 ≠ 0 ∧ u 1 ≠ 1 ∨ u 2 ≠ 0 ∧ u 2 ≠ 1 ∨ u 3 ≠ 0 ∧ u 3 ≠ 1)))) = true := by
    decide +kernel
  intro u hu
  exact of_decide_eq_true (List.all_eq_true.mp hshort u hu)

/-- Integer matrix word identities verified in kernel arithmetic. -/
private theorem m2_mat_identities :
    (m2_X_W * m2_X_W_inv = 1 ∧ m2_X_W_inv * m2_X_W = 1) ∧
    (m2_J_W * m2_J_W = 1) ∧
    (m2_X_W.transpose * m2_G_W * m2_X_W = m2_G_W) ∧
    (m2_J_W.transpose * m2_G_W * m2_J_W = m2_G_W) ∧
    (m2_M_orb_W * m2_M_orb_W_inv2 = (2 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ) ∧
     m2_M_orb_W_inv2 * m2_M_orb_W = (2 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ)) ∧
    (m2_A_W * m2_A_W_inv2 = (2 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ) ∧
     m2_A_W_inv2 * m2_A_W = (2 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ)) ∧
    (m2_M_orb_W.transpose * m2_G_W * m2_M_orb_W = orbGramMat ![2, 3, 4, 5, 6]) ∧
    (m2_X_W * m2_M_orb_W = m2_M_orb_W * orbXMat ![1, -1, 0, 0, 1, -1]) ∧
    ((-m2_J_W) * m2_M_orb_W = m2_M_orb_W * orbUMat ![2, 3, 4, 5, 6]) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    (ext i j; exact (by decide +kernel : ∀ i j : Fin 5, _ = _) i j)

private def m2_wX_list : List (Fin 5) := [1, 2, 1, 0, 2, 1, 2, 3, 2, 1]
private def m2_wJ_list : List (Fin 5) := [0, 1, 0, 2, 1, 0, 2, 1, 2, 4]
private def m2_wV_list : List (Fin 5) := [1, 2, 3, 1, 2, 0, 1, 2, 3, 4, 1, 2, 3, 0, 1]

private theorem m2_coxeter_word_X : (m2_wX_list.map m2_S_W).prod = m2_X_W := by
  ext i j; exact (by decide +kernel : ∀ i j : Fin 5, _ = _) i j

private theorem m2_coxeter_word_J : (m2_wJ_list.map m2_S_W).prod = m2_J_W := by
  ext i j; exact (by decide +kernel : ∀ i j : Fin 5, _ = _) i j

private theorem m2_coxeter_word_v :
    ((m2_wV_list.map m2_S_W).prod).mulVec (m2_a_W 2) = -m2_v_W := by
  ext i; exact (by decide +kernel : ∀ i : Fin 5, _ = _) i

private theorem m2_neg_v_coords :
    m2_A_W.mulVec ![3, 7, 9, 5, 1] = -m2_v_W := by
  ext i; exact (by decide +kernel : ∀ i : Fin 5, _ = _) i

end M2ThreeFiveData

section M2ThreeFiveProof

/-- The bilinear form `q_W` on `Fin 5 → ℚ` (in `bW`-coordinates). -/
noncomputable def m2_qWQ : LinearMap.BilinForm ℚ (Fin 5 → ℚ) :=
  Matrix.toBilin' (m2_G_W.map (Int.castRingHom ℚ))

/-- The bilinear form `q_W` on `Fin 5 → ℝ` (in `bW`-coordinates). -/
noncomputable def m2_qWR : LinearMap.BilinForm ℝ (Fin 5 → ℝ) :=
  Matrix.toBilin' (m2_G_W.map (Int.castRingHom ℝ))

private theorem m2_qWQ_apply (x y : Fin 5 → ℚ) :
    m2_qWQ x y =
      4 * x 0 * y 0 - 2 * (x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4) -
        (x 1 + x 2 + x 3) * y 4 - x 4 * (y 1 + y 2 + y 3) := by
  simp only [m2_qWQ, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_five,
    m2_G_W, Matrix.map_apply, Int.coe_castRingHom, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, Int.cast_zero, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
  ring

private theorem m2_qWR_apply (x y : Fin 5 → ℝ) :
    m2_qWR x y =
      4 * x 0 * y 0 - 2 * (x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4) -
        (x 1 + x 2 + x 3) * y 4 - x 4 * (y 1 + y 2 + y 3) := by
  simp only [m2_qWR, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_five,
    m2_G_W, Matrix.map_apply, Int.coe_castRingHom, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, Int.cast_zero, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
  ring

private theorem m2_qWQ_symm : m2_qWQ.IsSymm :=
  ⟨fun x y => by rw [m2_qWQ_apply, m2_qWQ_apply]; ring⟩

private theorem m2_qWR_symm : m2_qWR.IsSymm :=
  ⟨fun x y => by rw [m2_qWR_apply, m2_qWR_apply]; ring⟩

private theorem m2_qWQ_nondegenerate : m2_qWQ.Nondegenerate := by
  have hleft : ∀ x : Fin 5 → ℚ, (∀ y, m2_qWQ x y = 0) → x = 0 := by
    intro x hx
    have h0 := hx (Pi.single 0 1)
    have h1 := hx (Pi.single 1 1)
    have h2 := hx (Pi.single 2 1)
    have h3 := hx (Pi.single 3 1)
    have h4 := hx (Pi.single 4 1)
    simp [m2_qWQ_apply] at h0 h1 h2 h3 h4
    ext i; fin_cases i
    · change x 0 = 0; linarith
    · change x 1 = 0; linarith
    · change x 2 = 0; linarith
    · change x 3 = 0; linarith
    · change x 4 = 0; linarith
  exact ⟨hleft, fun x hx => hleft x fun y => by rw [m2_qWQ_symm.eq]; exact hx y⟩

/-- Diagonal Lorentz normal form `F_lor : (Fin 5 → ℝ) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin 4))`
for `m2_qWR`. -/
noncomputable def m2_F_lor : (Fin 5 → ℝ) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin 4)) where
  toFun c :=
    (2 * c 0,
      WithLp.toLp 2 fun i : Fin 4 =>
        match i with
        | ⟨0, _⟩ => Real.sqrt 2 * (c 1 + c 4 / 2)
        | ⟨1, _⟩ => Real.sqrt 2 * (c 2 + c 4 / 2)
        | ⟨2, _⟩ => Real.sqrt 2 * (c 3 + c 4 / 2)
        | ⟨3, _⟩ => Real.sqrt 2 * (c 4 / 2))
  invFun p := fun i : Fin 5 =>
    match i with
    | ⟨0, _⟩ => p.1 / 2
    | ⟨1, _⟩ => (p.2.ofLp 0 - p.2.ofLp 3) / Real.sqrt 2
    | ⟨2, _⟩ => (p.2.ofLp 1 - p.2.ofLp 3) / Real.sqrt 2
    | ⟨3, _⟩ => (p.2.ofLp 2 - p.2.ofLp 3) / Real.sqrt 2
    | ⟨4, _⟩ => Real.sqrt 2 * p.2.ofLp 3
  map_add' x y := by
    refine Prod.ext (by simp; ring) ?_
    ext i; fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' r x := by
    refine Prod.ext (by simp; ring) ?_
    ext i; fin_cases i <;> simp [Pi.smul_apply] <;> ring
  left_inv c := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    ext i; fin_cases i
    · change (2 * c 0) / 2 = c 0; ring
    · change (Real.sqrt 2 * (c 1 + c 4 / 2) - Real.sqrt 2 * (c 4 / 2)) / Real.sqrt 2 = c 1
      field_simp [hs]; ring
    · change (Real.sqrt 2 * (c 2 + c 4 / 2) - Real.sqrt 2 * (c 4 / 2)) / Real.sqrt 2 = c 2
      field_simp [hs]; ring
    · change (Real.sqrt 2 * (c 3 + c 4 / 2) - Real.sqrt 2 * (c 4 / 2)) / Real.sqrt 2 = c 3
      field_simp [hs]; ring
    · change Real.sqrt 2 * (Real.sqrt 2 * (c 4 / 2)) = c 4
      rw [← mul_assoc, hsq]; ring
  right_inv p := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsq' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    refine Prod.ext (by change 2 * (p.1 / 2) = p.1; ring) ?_
    ext i; fin_cases i
    · change Real.sqrt 2 * ((p.2.ofLp 0 - p.2.ofLp 3) / Real.sqrt 2 +
          (Real.sqrt 2 * p.2.ofLp 3) / 2) = p.2.ofLp 0
      field_simp [hs]; rw [hsq']; ring
    · change Real.sqrt 2 * ((p.2.ofLp 1 - p.2.ofLp 3) / Real.sqrt 2 +
          (Real.sqrt 2 * p.2.ofLp 3) / 2) = p.2.ofLp 1
      field_simp [hs]; rw [hsq']; ring
    · change Real.sqrt 2 * ((p.2.ofLp 2 - p.2.ofLp 3) / Real.sqrt 2 +
          (Real.sqrt 2 * p.2.ofLp 3) / 2) = p.2.ofLp 2
      field_simp [hs]; rw [hsq']; ring
    · change Real.sqrt 2 * ((Real.sqrt 2 * p.2.ofLp 3) / 2) = p.2.ofLp 3
      rw [mul_div_assoc', ← mul_assoc, hsq]; ring

private theorem m2_F_lor_pairing (x y : Fin 5 → ℝ) :
    HGM.Lorentz.pairing (m2_F_lor x) (m2_F_lor y) = m2_qWR x y := by
  have hsq' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [HGM.Lorentz.pairing, PiLp.inner_apply, Fin.sum_univ_four, m2_qWR_apply]
  simp only [m2_F_lor, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply,
    conj_trivial, WithLp.ofLp_toLp]
  ring_nf
  rw [hsq']
  ring

/-- Normalized `(-2)`-roots `α_0, …, α_4` of `[3, 4, 3, 4]` in `Fin 5 → ℝ`. -/
noncomputable def m2_alphaR : Fin 5 → (Fin 5 → ℝ)
  | ⟨0, _⟩ => (Real.sqrt 2 / 2) • (fun j => (m2_a_W 0 j : ℝ))
  | ⟨1, _⟩ => (Real.sqrt 2 / 2) • (fun j => (m2_a_W 1 j : ℝ))
  | ⟨2, _⟩ => fun j => (m2_a_W 2 j : ℝ)
  | ⟨3, _⟩ => fun j => (m2_a_W 3 j : ℝ)
  | ⟨4, _⟩ => (Real.sqrt 2 / 2) • (fun j => (m2_a_W 4 j : ℝ))

private theorem fin5_forall {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i : Fin 5, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private theorem m2_alphaR_diag (i : Fin 5) : m2_qWR (m2_alphaR i) (m2_alphaR i) = -2 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  revert i
  refine fin5_forall ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [m2_alphaR, m2_a_W, m2_qWR_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]; nlinarith [hsq])

private theorem m2_alphaR_off (i j : Fin 5) (hij : i ≠ j) :
    m2_qWR (m2_alphaR i) (m2_alphaR j) = 0 ∨ m2_qWR (m2_alphaR i) (m2_alphaR j) = 1 ∨
      m2_qWR (m2_alphaR i) (m2_alphaR j) = Real.sqrt 2 ∨ 2 ≤ m2_qWR (m2_alphaR i) (m2_alphaR j) := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  revert hij j i
  refine fin5_forall ?_ ?_ ?_ ?_ ?_ <;>
    (refine fin5_forall ?_ ?_ ?_ ?_ ?_ <;> intro hij)
  all_goals
    first
    | exact absurd rfl hij
    | (simp only [m2_alphaR, m2_a_W, m2_qWR_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat];
       first
       | (left; nlinarith [hsq])
       | (right; left; nlinarith [hsq])
       | (right; right; left; nlinarith [hsq]))

/-- The Coxeter reflection `rootReflEquiv m2_qWR (m2_alphaR i)` coincides with integer matrix
multiplication by `m2_S_W i`! -/
private theorem m2_rootRefl_eq_S_W (k : Fin 5) (x : Fin 5 → ℝ) :
    HGM.Core.CoxeterTits.rootReflEquiv m2_qWR (m2_alphaR k) (m2_alphaR_diag k) x =
      ((m2_S_W k).map (Int.castRingHom ℝ)).mulVec x := by
  have hsq' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [HGM.Core.CoxeterTits.rootReflEquiv_apply]
  revert k
  refine fin5_forall ?_ ?_ ?_ ?_ ?_ <;>
    (apply _root_.funext; refine fin5_forall ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [m2_alphaR, m2_a_W, m2_qWR_apply,
        m2_S_W, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.map_apply,
        Int.coe_castRingHom, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat];
       ring_nf; try rw [hsq']; ring))

/-- Integer matrix action on `Fin 5 → ℝ` as a linear map. -/
private def m2_matR (M : Matrix (Fin 5) (Fin 5) ℤ) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
  Matrix.mulVecLin (M.map (Int.castRingHom ℝ))

private theorem m2_matR_mul (M₁ M₂ : Matrix (Fin 5) (Fin 5) ℤ) (x : Fin 5 → ℝ) :
    m2_matR (M₁ * M₂) x = m2_matR M₁ (m2_matR M₂ x) := by
  simp only [m2_matR, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  congr 1
  ext i j
  simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

/-- No integer vector `c : Fin 5 → ℤ` with `c 0 = 0` and `q_W(c, c) = -2` can have its mod-4
reduction in `m2_orb4_list`. -/
private theorem m2_not_mem_orb4_of_short_O (c : Fin 5 → ℤ)
    (hc0 : c 0 = 0)
    (hq : m2_qWR (fun i => (c i : ℝ)) (fun i => (c i : ℝ)) = -2)
    (hmem : (fun i => (c i : ZMod 4)) ∈ m2_orb4_list) : False := by
  have hsum_R : ((2 * c 1 + c 4 : ℤ) : ℝ) ^ 2 + ((2 * c 2 + c 4 : ℤ) : ℝ) ^ 2 +
      ((2 * c 3 + c 4 : ℤ) : ℝ) ^ 2 + ((c 4 : ℤ) : ℝ) ^ 2 = 4 := by
    rw [m2_qWR_apply, hc0, Int.cast_zero] at hq
    push_cast
    linarith
  have hsum : (2 * c 1 + c 4) ^ 2 + (2 * c 2 + c 4) ^ 2 + (2 * c 3 + c 4) ^ 2 + c 4 ^ 2 = 4 := by
    exact_mod_cast hsum_R
  have hc4_sq : c 4 ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (2 * c 1 + c 4), sq_nonneg (2 * c 2 + c 4), sq_nonneg (2 * c 3 + c 4)]
  have hc4_bd : -2 ≤ c 4 ∧ c 4 ≤ 2 := by constructor <;> nlinarith
  have hu0 : (fun i => (c i : ZMod 4)) 0 = 0 := by simp [hc0]
  have hmod := m2_orb4_no_short_O_mod4 _ hmem hu0
  have hnot_even : c 4 ≠ 0 ∧ c 4 ≠ 2 ∧ c 4 ≠ -2 := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      (rw [h] at hmod; rcases hmod with ⟨h1, _⟩ | ⟨h3, _⟩
       · exact absurd h1 (by decide)
       · exact absurd h3 (by decide))
  have hc4_pm1 : c 4 = 1 ∨ c 4 = -1 := by omega
  rcases hc4_pm1 with h1 | hm1
  · have h1_mod : (c 4 : ZMod 4) = 1 := by rw [h1]; decide
    have hbad : (c 1 : ZMod 4) ≠ 0 ∧ (c 1 : ZMod 4) ≠ 3 ∨
        (c 2 : ZMod 4) ≠ 0 ∧ (c 2 : ZMod 4) ≠ 3 ∨
        (c 3 : ZMod 4) ≠ 0 ∧ (c 3 : ZMod 4) ≠ 3 := by
      rcases hmod with ⟨_, h⟩ | ⟨h3, _⟩
      · exact h
      · rw [h1_mod] at h3; exact absurd h3 (by decide)
    have hodd_sq : ∀ x : ℤ, 1 ≤ (2 * x + 1) ^ 2 := fun x => by
      have hpm : 2 * x + 1 ≤ -1 ∨ 1 ≤ 2 * x + 1 := by omega
      rcases hpm with h | h <;> nlinarith
    have hsq1 : (2 * c 1 + 1) ^ 2 = 1 := by
      rw [h1] at hsum; nlinarith [hodd_sq (c 1), hodd_sq (c 2), hodd_sq (c 3)]
    have hsq2 : (2 * c 2 + 1) ^ 2 = 1 := by
      rw [h1] at hsum; nlinarith [hodd_sq (c 1), hodd_sq (c 2), hodd_sq (c 3)]
    have hsq3 : (2 * c 3 + 1) ^ 2 = 1 := by
      rw [h1] at hsum; nlinarith [hodd_sq (c 1), hodd_sq (c 2), hodd_sq (c 3)]
    have hmem03 : ∀ x : ℤ, (2 * x + 1) ^ 2 = 1 → (x : ZMod 4) = 0 ∨ (x : ZMod 4) = 3 := by
      intro x hx
      have hpm : 2 * x + 1 = 1 ∨ 2 * x + 1 = -1 := sq_eq_one_iff.mp hx
      have hx01 : x = 0 ∨ x = -1 := by omega
      rcases hx01 with rfl | rfl
      · left; decide
      · right; decide
    rcases hbad with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases hmem03 (c 1) hsq1 with h | h <;> contradiction
    · rcases hmem03 (c 2) hsq2 with h | h <;> contradiction
    · rcases hmem03 (c 3) hsq3 with h | h <;> contradiction
  · have hm1_mod : (c 4 : ZMod 4) = 3 := by rw [hm1]; decide
    have hbad : (c 1 : ZMod 4) ≠ 0 ∧ (c 1 : ZMod 4) ≠ 1 ∨
        (c 2 : ZMod 4) ≠ 0 ∧ (c 2 : ZMod 4) ≠ 1 ∨
        (c 3 : ZMod 4) ≠ 0 ∧ (c 3 : ZMod 4) ≠ 1 := by
      rcases hmod with ⟨h1, _⟩ | ⟨_, h⟩
      · rw [hm1_mod] at h1; exact absurd h1 (by decide)
      · exact h
    have hodd_sq : ∀ x : ℤ, 1 ≤ (2 * x - 1) ^ 2 := fun x => by
      have hpm : 2 * x - 1 ≤ -1 ∨ 1 ≤ 2 * x - 1 := by omega
      rcases hpm with h | h <;> nlinarith
    have hsq1 : (2 * c 1 - 1) ^ 2 = 1 := by
      rw [hm1] at hsum; nlinarith [hodd_sq (c 1), hodd_sq (c 2), hodd_sq (c 3)]
    have hsq2 : (2 * c 2 - 1) ^ 2 = 1 := by
      rw [hm1] at hsum; nlinarith [hodd_sq (c 1), hodd_sq (c 2), hodd_sq (c 3)]
    have hsq3 : (2 * c 3 - 1) ^ 2 = 1 := by
      rw [hm1] at hsum; nlinarith [hodd_sq (c 1), hodd_sq (c 2), hodd_sq (c 3)]
    have hmem01 : ∀ x : ℤ, (2 * x - 1) ^ 2 = 1 → (x : ZMod 4) = 0 ∨ (x : ZMod 4) = 1 := by
      intro x hx
      have hpm : 2 * x - 1 = 1 ∨ 2 * x - 1 = -1 := sq_eq_one_iff.mp hx
      have hx01 : x = 0 ∨ x = 1 := by omega
      rcases hx01 with rfl | rfl
      · left; decide
      · right; decide
    rcases hbad with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases hmem01 (c 1) hsq1 with h | h <;> contradiction
    · rcases hmem01 (c 2) hsq2 with h | h <;> contradiction
    · rcases hmem01 (c 3) hsq3 with h | h <;> contradiction

/-- `evalF : (Fin 5 →₀ ℝ) →ₗ[ℝ] (Fin 5 → ℝ)` sending `e_i ↦ m2_alphaR i` is injective. -/
private theorem m2_evalF_injective :
    Function.Injective (Finsupp.linearCombination ℝ m2_alphaR) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  let d : Fin 5 → ℝ :=
    ![u 0 * (Real.sqrt 2 / 2), u 1 * (Real.sqrt 2 / 2), u 2, u 3, u 4 * (Real.sqrt 2 / 2)]
  have hAd : (m2_A_W.map (Int.castRingHom ℝ)).mulVec d = 0 := by
    ext i
    have hi := congrFun hu i
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_five] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, m2_alphaR] at hi
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, m2_A_W, Matrix.of_apply,
      Matrix.map_apply, Int.coe_castRingHom, d, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply]
    linarith
  have h2d : (2 : ℝ) • d = 0 := by
    have hmul := congrArg (m2_A_W_inv2.map (Int.castRingHom ℝ)).mulVec hAd
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at hmul
    have hprod : m2_A_W_inv2.map (Int.castRingHom ℝ) * m2_A_W.map (Int.castRingHom ℝ) =
        (2 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
      have hZ := m2_mat_identities.2.2.2.2.2.1.2
      ext i j
      have hij := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hZ i) j)
      simpa [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Matrix.one_apply] using hij
    rw [hprod, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact hmul
  have hd0 : ∀ i : Fin 5, d i = 0 := fun i => by
    have hi := congrFun h2d i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    linarith
  have hs2 : Real.sqrt 2 / 2 ≠ 0 := by positivity
  ext i
  fin_cases i
  · change u 0 = 0; have := hd0 0; dsimp [d] at this; exact (mul_eq_zero.mp this).resolve_right hs2
  · change u 1 = 0; have := hd0 1; dsimp [d] at this; exact (mul_eq_zero.mp this).resolve_right hs2
  · change u 2 = 0; exact hd0 2
  · change u 3 = 0; exact hd0 3
  · change u 4 = 0; have := hd0 4; dsimp [d] at this; exact (mul_eq_zero.mp this).resolve_right hs2

/-! ### Coxeter group `[3, 4, 3, 4]` pullback and half-space / future-cone invariants -/

private noncomputable abbrev m2_G_coxeter : HGM.Core.CoxeterTits.GramData (Fin 5) :=
  ⟨fun i j => m2_qWR (m2_alphaR i) (m2_alphaR j), fun _ _ => m2_qWR_symm.eq _ _,
    m2_alphaR_diag, m2_alphaR_off⟩

private noncomputable abbrev m2_s (i : Fin 5) : m2_G_coxeter.coxeterMatrix.Group :=
  m2_G_coxeter.coxeterMatrix.simple i

private noncomputable abbrev m2_ρ :
    m2_G_coxeter.coxeterMatrix.Group →* ((Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ)) :=
  HGM.Core.CoxeterTits.geomRepPullback m2_qWR m2_qWR_symm m2_alphaR m2_alphaR_diag m2_alphaR_off

private noncomputable def m2_wX : m2_G_coxeter.coxeterMatrix.Group :=
  (m2_wX_list.map m2_s).prod

private noncomputable def m2_wJ : m2_G_coxeter.coxeterMatrix.Group :=
  (m2_wJ_list.map m2_s).prod

private noncomputable def m2_wV : m2_G_coxeter.coxeterMatrix.Group :=
  (m2_wV_list.map m2_s).prod

private noncomputable def m2_evalF : (Fin 5 →₀ ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
  Finsupp.linearCombination ℝ m2_alphaR

private theorem m2_ρ_S (i : Fin 5) (x : Fin 5 → ℝ) :
    m2_ρ (m2_s i) x = m2_matR (m2_S_W i) x := by
  have hs := HGM.Core.CoxeterTits.geomRepPullback_simple m2_qWR m2_qWR_symm m2_alphaR
    m2_alphaR_diag m2_alphaR_off i
  dsimp only at hs
  rw [hs]
  exact m2_rootRefl_eq_S_W i x

private theorem m2_ρ_list (L : List (Fin 5)) (x : Fin 5 → ℝ) :
    m2_ρ (L.map m2_s).prod x = m2_matR (L.map m2_S_W).prod x := by
  induction L generalizing x with
  | nil => simp [m2_matR]
  | cons i t ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, LinearEquiv.mul_apply, ih, m2_ρ_S,
      ← m2_matR_mul]

private theorem m2_list_mem_parabolic (I : Set (Fin 5)) (L : List (Fin 5)) (hL : ∀ i ∈ L, i ∈ I) :
    (L.map m2_s).prod ∈ Subgroup.closure (m2_G_coxeter.coxeterMatrix.simple '' I) := by
  induction L with
  | nil => exact Subgroup.one_mem _
  | cons i t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure ⟨i, hL i (by simp), rfl⟩)
      (ih fun j hj => hL j (by simp [hj]))

private theorem m2_ρ_X (x : Fin 5 → ℝ) : m2_ρ m2_wX x = m2_matR m2_X_W x := by
  rw [m2_wX, m2_ρ_list, m2_coxeter_word_X]

private theorem m2_ρ_Xinv (x : Fin 5 → ℝ) : m2_ρ m2_wX⁻¹ x = m2_matR m2_X_W_inv x := by
  have hinv : m2_ρ m2_wX (m2_matR m2_X_W_inv x) = x := by
    rw [m2_ρ_X, ← m2_matR_mul, m2_mat_identities.1.1]; simp [m2_matR]
  calc m2_ρ m2_wX⁻¹ x = m2_ρ m2_wX⁻¹ (m2_ρ m2_wX (m2_matR m2_X_W_inv x)) := by rw [hinv]
    _ = m2_matR m2_X_W_inv x := by
      rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

private theorem m2_ρ_J (x : Fin 5 → ℝ) : m2_ρ m2_wJ x = m2_matR m2_J_W x := by
  rw [m2_wJ, m2_ρ_list, m2_coxeter_word_J]

private theorem m2_ρ_Jinv (x : Fin 5 → ℝ) : m2_ρ m2_wJ⁻¹ x = m2_matR m2_J_W x := by
  have hinv : m2_ρ m2_wJ (m2_matR m2_J_W x) = x := by
    rw [m2_ρ_J, ← m2_matR_mul, m2_mat_identities.2.1]; simp [m2_matR]
  calc m2_ρ m2_wJ⁻¹ x = m2_ρ m2_wJ⁻¹ (m2_ρ m2_wJ (m2_matR m2_J_W x)) := by rw [hinv]
    _ = m2_matR m2_J_W x := by
      rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

private theorem m2_ρ_wV : m2_ρ m2_wV (m2_alphaR 2) = fun j => (-m2_v_W j : ℝ) := by
  rw [m2_wV, m2_ρ_list]
  ext i
  have hi := congrArg (Int.cast : ℤ → ℝ) (congrFun m2_coxeter_word_v i)
  simpa [m2_matR, m2_alphaR, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul] using hi

private theorem m2_evalF_zero (x : Fin 5 →₀ ℝ) : m2_evalF x 0 = -(Real.sqrt 2 / 2) * x 4 := by
  rw [m2_evalF, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_five]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, m2_alphaR, m2_a_W,
    Matrix.cons_val_zero, Int.cast_zero, Int.cast_neg, Int.cast_one]
  ring

private theorem m2_qWR_le_of_x3_zero (x : Fin 5 →₀ ℝ) (hx3 : x 3 = 0) :
    m2_qWR (m2_evalF x) (m2_evalF x) ≤ -4 * (m2_evalF x 0) ^ 2 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hx_split : m2_evalF x =
      (x 0 • m2_alphaR 0 + x 1 • m2_alphaR 1 + x 2 • m2_alphaR 2) + x 4 • m2_alphaR 4 := by
    rw [m2_evalF, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
      Fin.sum_univ_five, hx3, zero_smul, add_zero]
  set y := x 0 • m2_alphaR 0 + x 1 • m2_alphaR 1 + x 2 • m2_alphaR 2
  have hy0 : y 0 = 0 := by simp [y, m2_alphaR, m2_a_W]
  have hy_orth : m2_qWR y (m2_alphaR 4) = 0 := by
    have h04 : m2_qWR (m2_alphaR 0) (m2_alphaR 4) = 0 := by
      simp only [m2_alphaR, m2_a_W, m2_qWR_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]; ring
    have h14 : m2_qWR (m2_alphaR 1) (m2_alphaR 4) = 0 := by
      simp only [m2_alphaR, m2_a_W, m2_qWR_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]; ring
    have h24 : m2_qWR (m2_alphaR 2) (m2_alphaR 4) = 0 := by
      simp only [m2_alphaR, m2_a_W, m2_qWR_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]; ring
    simp only [y, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h04, h14, h24, mul_zero, add_zero]
  have hy_nonpos : m2_qWR y y ≤ 0 := by
    rw [m2_qWR_apply, hy0]
    nlinarith [sq_nonneg (2 * y 1 + y 4), sq_nonneg (2 * y 2 + y 4),
      sq_nonneg (2 * y 3 + y 4), sq_nonneg (y 4)]
  have hq_exp : m2_qWR (m2_evalF x) (m2_evalF x) = m2_qWR y y - 2 * x 4 ^ 2 := by
    simp only [hx_split, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      m2_qWR_symm.eq (m2_alphaR 4) y, hy_orth, m2_alphaR_diag 4]
    ring
  have h4eq : 4 * (m2_evalF x 0) ^ 2 = 2 * x 4 ^ 2 := by
    rw [m2_evalF_zero x]; nlinarith [hsq]
  linarith

private def m2_Good (x : Fin 5 →₀ ℝ) : Prop :=
  (∃ u : m2_G_coxeter.coxeterMatrix.Group, x = m2_G_coxeter.geomRep u (Finsupp.single 2 1)) ∧
  HGM.Core.CoxeterTits.GramData.PosRoot x ∧
  (∃ c : Fin 5 → ℤ, m2_evalF x = (fun j => (c j : ℝ)) ∧ (fun j => (c j : ZMod 4)) ∈ m2_orb4_list)

private theorem m2_good_q (x : Fin 5 →₀ ℝ) (hx : m2_Good x) :
    m2_qWR (m2_evalF x) (m2_evalF x) = -2 := by
  rcases hx with ⟨⟨u, rfl⟩, _, _⟩
  have hequiv := HGM.Core.CoxeterTits.geomRepPullback_equiv m2_qWR m2_qWR_symm m2_alphaR
    m2_alphaR_diag m2_alphaR_off u (Finsupp.single 2 1)
  have hisom := HGM.Core.CoxeterTits.geomRepPullback_isometry m2_qWR m2_qWR_symm m2_alphaR
    m2_alphaR_diag m2_alphaR_off u
  have hev : m2_evalF (m2_G_coxeter.geomRep u (Finsupp.single 2 1)) = m2_ρ u (m2_alphaR 2) := by
    change Finsupp.linearCombination ℝ m2_alphaR (m2_G_coxeter.geomRep u (Finsupp.single 2 1)) =
      m2_ρ u (m2_alphaR 2)
    rw [← hequiv]
    simp [m2_ρ, Finsupp.linearCombination_single]
  rw [hev, hisom, m2_alphaR_diag 2]

private theorem m2_good_step (g : m2_G_coxeter.coxeterMatrix.Group) (M : Matrix (Fin 5) (Fin 5) ℤ)
    (hρg : ∀ v, m2_ρ g v = m2_matR M v)
    (hM4 : ∀ u ∈ m2_orb4_list, (M.map (Int.castRingHom (ZMod 4))).mulVec u ∈ m2_orb4_list)
    (hpar : g ∈ Subgroup.closure (m2_G_coxeter.coxeterMatrix.simple '' ({0, 1, 2, 3} : Set (Fin 5))) ∨
      g ∈ Subgroup.closure (m2_G_coxeter.coxeterMatrix.simple '' ({0, 1, 2, 4} : Set (Fin 5))))
    (x : Fin 5 →₀ ℝ) (hx : m2_Good x) :
    m2_Good (m2_G_coxeter.geomRep g x) := by
  have hequiv := HGM.Core.CoxeterTits.geomRepPullback_equiv m2_qWR m2_qWR_symm m2_alphaR
    m2_alphaR_diag m2_alphaR_off
  rcases hx with ⟨⟨u, rfl⟩, hpos, ⟨c, hc_eq, hc4⟩⟩
  have hq_x : m2_qWR (m2_evalF (m2_G_coxeter.geomRep u (Finsupp.single 2 1)))
      (m2_evalF (m2_G_coxeter.geomRep u (Finsupp.single 2 1))) = -2 :=
    m2_good_q _ ⟨⟨u, rfl⟩, hpos, ⟨c, hc_eq, hc4⟩⟩
  have hroot : ∃ u', m2_G_coxeter.geomRep g (m2_G_coxeter.geomRep u (Finsupp.single 2 1)) =
      m2_G_coxeter.geomRep u' (Finsupp.single 2 1) :=
    ⟨g * u, by rw [map_mul, LinearEquiv.mul_apply]⟩
  have hpos' : HGM.Core.CoxeterTits.GramData.PosRoot
      (m2_G_coxeter.geomRep g (m2_G_coxeter.geomRep u (Finsupp.single 2 1))) := by
    rcases m2_G_coxeter.geomRep_posRoot_or_negRoot (g * u) 2 with hp | hn
    · simpa [map_mul] using hp
    · exfalso
      rw [map_mul, LinearEquiv.mul_apply] at hn
      have hc0 : c 0 = 0 := by
        rcases hpar with hgO | hge
        · have hx4 : (m2_G_coxeter.geomRep u (Finsupp.single 2 1)) 4 = 0 :=
            m2_G_coxeter.parabolic_support_of_pos_neg {0, 1, 2, 3} hgO hpos.2 hn.2 (by simp)
          have h0R : (c 0 : ℝ) = 0 := by
            have := congrFun hc_eq 0
            rw [m2_evalF_zero, hx4, mul_zero] at this
            exact this.symm
          exact_mod_cast h0R
        · have hx3 : (m2_G_coxeter.geomRep u (Finsupp.single 2 1)) 3 = 0 :=
            m2_G_coxeter.parabolic_support_of_pos_neg {0, 1, 2, 4} hge hpos.2 hn.2 (by simp)
          have hle := m2_qWR_le_of_x3_zero _ hx3
          rw [hq_x] at hle
          have h0eq : m2_evalF (m2_G_coxeter.geomRep u (Finsupp.single 2 1)) 0 = (c 0 : ℝ) :=
            congrFun hc_eq 0
          rw [h0eq] at hle
          have hsq_le : (c 0 : ℝ) ^ 2 ≤ 1 / 2 := by linarith
          have hc0_sq : (c 0) ^ 2 = 0 := by
            have hZ : (c 0) ^ 2 ≤ 0 := by
              by_contra hgt
              push_neg at hgt
              have h1 : (1 : ℝ) ≤ (c 0 : ℝ) ^ 2 := by
                exact_mod_cast (show (1 : ℤ) ≤ c 0 ^ 2 by omega)
              linarith
            nlinarith [sq_nonneg (c 0)]
          nlinarith
      rw [hc_eq] at hq_x
      exact m2_not_mem_orb4_of_short_O c hc0 hq_x hc4
  refine ⟨hroot, hpos', M.mulVec c, ?_, ?_⟩
  · change Finsupp.linearCombination ℝ m2_alphaR
      (m2_G_coxeter.geomRep g (m2_G_coxeter.geomRep u (Finsupp.single 2 1))) = _
    rw [← hequiv]
    change m2_ρ g (m2_evalF (m2_G_coxeter.geomRep u (Finsupp.single 2 1))) = _
    rw [hc_eq, hρg]
    ext i; simp [m2_matR, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  · have hmod : (fun j => ((M.mulVec c j : ℤ) : ZMod 4)) =
        (M.map (Int.castRingHom (ZMod 4))).mulVec (fun j => (c j : ZMod 4)) := by
      ext i; simp [Matrix.mulVec, dotProduct]
    rw [hmod]
    exact hM4 _ hc4

private theorem m2_good_closure (w : m2_G_coxeter.coxeterMatrix.Group)
    (hw : w ∈ Subgroup.closure ({m2_wX, m2_wJ} : Set m2_G_coxeter.coxeterMatrix.Group)) :
    (∀ x, m2_Good x → m2_Good (m2_G_coxeter.geomRep w x)) ∧
      (∀ x, m2_Good x → m2_Good (m2_G_coxeter.geomRep w⁻¹ x)) := by
  have hwX_par : m2_wX ∈ Subgroup.closure (m2_G_coxeter.coxeterMatrix.simple '' ({0, 1, 2, 3} : Set (Fin 5))) :=
    m2_list_mem_parabolic {0, 1, 2, 3} m2_wX_list (by intro i hi; fin_cases i <;> simp [m2_wX_list] at hi ⊢)
  have hwJ_par : m2_wJ ∈ Subgroup.closure (m2_G_coxeter.coxeterMatrix.simple '' ({0, 1, 2, 4} : Set (Fin 5))) :=
    m2_list_mem_parabolic {0, 1, 2, 4} m2_wJ_list (by intro i hi; fin_cases i <;> simp [m2_wJ_list] at hi ⊢)
  refine Subgroup.closure_induction
    (p := fun w _ => (∀ x, m2_Good x → m2_Good (m2_G_coxeter.geomRep w x)) ∧
      (∀ x, m2_Good x → m2_Good (m2_G_coxeter.geomRep w⁻¹ x)))
    ?_ ?_ ?_ ?_ hw
  · rintro g (rfl | rfl)
    · exact ⟨m2_good_step m2_wX m2_X_W m2_ρ_X (fun u hu => (m2_orb4_closed_bool.2 u hu).1) (Or.inl hwX_par),
        m2_good_step m2_wX⁻¹ m2_X_W_inv m2_ρ_Xinv (fun u hu => (m2_orb4_closed_bool.2 u hu).2.1)
          (Or.inl (Subgroup.inv_mem _ hwX_par))⟩
    · exact ⟨m2_good_step m2_wJ m2_J_W m2_ρ_J (fun u hu => (m2_orb4_closed_bool.2 u hu).2.2) (Or.inr hwJ_par),
        m2_good_step m2_wJ⁻¹ m2_J_W m2_ρ_Jinv (fun u hu => (m2_orb4_closed_bool.2 u hu).2.2)
          (Or.inr (Subgroup.inv_mem _ hwJ_par))⟩
  · exact ⟨fun x hx => by simpa using hx, fun x hx => by simpa using hx⟩
  · intro a b _ _ ha hb
    refine ⟨fun x hx => by rw [map_mul, LinearEquiv.mul_apply]; exact ha.1 _ (hb.1 x hx),
      fun x hx => by rw [_root_.mul_inv_rev, map_mul, LinearEquiv.mul_apply]; exact hb.2 _ (ha.2 x hx)⟩
  · intro a _ ha
    exact ⟨ha.2, fun x hx => by simpa using ha.1 x hx⟩

private theorem m2_good_u0 : m2_Good (m2_G_coxeter.geomRep m2_wV (Finsupp.single 2 1)) := by
  have hsq' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set u₀ : Fin 5 →₀ ℝ := m2_G_coxeter.geomRep m2_wV (Finsupp.single 2 1)
  have hu₀_eval : m2_evalF u₀ = fun j => (-m2_v_W j : ℝ) := by
    have hequiv := HGM.Core.CoxeterTits.geomRepPullback_equiv m2_qWR m2_qWR_symm m2_alphaR
      m2_alphaR_diag m2_alphaR_off m2_wV (Finsupp.single 2 1)
    change Finsupp.linearCombination ℝ m2_alphaR u₀ = _
    rw [← hequiv]
    simpa [m2_ρ, Finsupp.linearCombination_single] using m2_ρ_wV
  have hu₀_eq : u₀ =
      (3 * Real.sqrt 2) • Finsupp.single 0 1 + (7 * Real.sqrt 2) • Finsupp.single 1 1 +
      (9 : ℝ) • Finsupp.single 2 1 + (5 : ℝ) • Finsupp.single 3 1 +
      Real.sqrt 2 • Finsupp.single 4 1 := by
    apply m2_evalF_injective
    change m2_evalF u₀ = _
    rw [hu₀_eval]
    ext i
    have hi := congrArg (Int.cast : ℤ → ℝ) (congrFun m2_neg_v_coords i)
    simp only [map_add, map_smul, Finsupp.linearCombination_single, one_smul,
      Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, m2_alphaR, m2_A_W, Matrix.mulVec,
      dotProduct, Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_one] at hi ⊢
    ring_nf at hi ⊢
    rw [hsq']
    linarith
  refine ⟨⟨m2_wV, rfl⟩, ⟨?_, ?_⟩, -m2_v_W, ?_, m2_orb4_closed_bool.1⟩
  · intro h0
    have := congrArg (fun f : Fin 5 →₀ ℝ => f 2) (hu₀_eq.symm.trans h0)
    simp at this
  · intro k
    rw [hu₀_eq]
    fin_cases k <;> simp
  · rw [hu₀_eval]; ext j; simp

private def m2_IsFut (x : Fin 5 → ℝ) : Prop := ‖(m2_F_lor x).2‖ < (m2_F_lor x).1

private theorem m2_fut_X_step (M : Matrix (Fin 5) (Fin 5) ℤ)
    (hMisom : M.transpose * m2_G_W * M = m2_G_W)
    (hM0 : ∀ j : Fin 5, M 0 j = if j = 0 then 1 else 0)
    (x : Fin 5 → ℝ) (hx : m2_IsFut x) : m2_IsFut (m2_matR M x) := by
  have hq_pres : m2_qWR (m2_matR M x) (m2_matR M x) = m2_qWR x x := by
    have hMR : (M.map (Int.castRingHom ℝ)).transpose * m2_G_W.map (Int.castRingHom ℝ) *
        M.map (Int.castRingHom ℝ) = m2_G_W.map (Int.castRingHom ℝ) := by
      ext i j
      have hij := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hMisom i) j)
      simpa [Matrix.mul_apply, Int.cast_sum, Int.cast_mul] using hij
    simp only [m2_qWR, m2_matR, Matrix.mulVecLin_apply, Matrix.toBilin'_apply']
    calc ((M.map (Int.castRingHom ℝ)).mulVec x) ⬝ᵥ
          ((m2_G_W.map (Int.castRingHom ℝ)).mulVec ((M.map (Int.castRingHom ℝ)).mulVec x))
        = (Matrix.vecMul x (M.map (Int.castRingHom ℝ)).transpose) ⬝ᵥ
            (((m2_G_W.map (Int.castRingHom ℝ)) * (M.map (Int.castRingHom ℝ))).mulVec x) := by
          rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose]
      _ = x ⬝ᵥ (((M.map (Int.castRingHom ℝ)).transpose *
            m2_G_W.map (Int.castRingHom ℝ) * M.map (Int.castRingHom ℝ)).mulVec x) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.mul_assoc]
      _ = x ⬝ᵥ ((m2_G_W.map (Int.castRingHom ℝ)).mulVec x) := by rw [hMR]
  have h0_eq : (m2_matR M x) 0 = x 0 := by
    simp only [m2_matR, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.coe_castRingHom, hM0, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h1 : (m2_F_lor (m2_matR M x)).1 = (m2_F_lor x).1 := by simp [m2_F_lor, h0_eq]
  have hquad : HGM.Lorentz.quadratic (m2_F_lor (m2_matR M x)) = HGM.Lorentz.quadratic (m2_F_lor x) := by
    change HGM.Lorentz.pairing _ _ = HGM.Lorentz.pairing _ _
    rw [m2_F_lor_pairing, m2_F_lor_pairing, hq_pres]
  rw [HGM.Lorentz.quadratic_eq, HGM.Lorentz.quadratic_eq, h1] at hquad
  have hnorm_sq : ‖(m2_F_lor (m2_matR M x)).2‖ ^ 2 = ‖(m2_F_lor x).2‖ ^ 2 := by linarith
  have hnorm_eq : ‖(m2_F_lor (m2_matR M x)).2‖ = ‖(m2_F_lor x).2‖ := by
    nlinarith [norm_nonneg (m2_F_lor (m2_matR M x)).2, norm_nonneg (m2_F_lor x).2]
  change ‖(m2_F_lor (m2_matR M x)).2‖ < (m2_F_lor (m2_matR M x)).1
  rw [hnorm_eq, h1]; exact hx

private theorem m2_fut_J (x : Fin 5 → ℝ) (hx : m2_IsFut x) : m2_IsFut (m2_matR m2_J_W x) := by
  dsimp [m2_IsFut] at hx
  let eH : Fin 5 → ℝ := ![1, 0, 0, 0, 1]
  have heH_fix : m2_matR m2_J_W eH = eH := by
    ext i; fin_cases i <;>
      (simp [m2_matR, m2_J_W, eH, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; try norm_num)
  have hisom := HGM.Core.CoxeterTits.geomRepPullback_isometry m2_qWR m2_qWR_symm m2_alphaR
    m2_alphaR_diag m2_alphaR_off m2_wJ
  have hJ_isom : ∀ u v, m2_qWR (m2_matR m2_J_W u) (m2_matR m2_J_W v) = m2_qWR u v := by
    intro u v; rw [← m2_ρ_J u, ← m2_ρ_J v]; exact hisom u v
  have heH_fut : m2_F_lor eH ∈ HGM.Lorentz.futureCone := by
    rw [HGM.Lorentz.mem_futureCone]
    have hq : 0 ≤ HGM.Lorentz.quadratic (m2_F_lor eH) := by
      change 0 ≤ HGM.Lorentz.pairing (m2_F_lor eH) (m2_F_lor eH)
      rw [m2_F_lor_pairing, m2_qWR_apply]
      simp [eH]; norm_num
    rw [HGM.Lorentz.quadratic_eq] at hq
    have h1 : 0 ≤ (m2_F_lor eH).1 := by simp [m2_F_lor, eH]
    nlinarith [norm_nonneg (m2_F_lor eH).2]
  have hq_pos : 0 < HGM.Lorentz.quadratic (m2_F_lor (m2_matR m2_J_W x)) := by
    change 0 < HGM.Lorentz.pairing (m2_F_lor (m2_matR m2_J_W x)) (m2_F_lor (m2_matR m2_J_W x))
    rw [m2_F_lor_pairing, hJ_isom, ← m2_F_lor_pairing]
    change 0 < HGM.Lorentz.quadratic (m2_F_lor x)
    rw [HGM.Lorentz.quadratic_eq]; nlinarith [norm_nonneg (m2_F_lor x).2]
  have hpair_pos : 0 < HGM.Lorentz.pairing (m2_F_lor (m2_matR m2_J_W x)) (m2_F_lor eH) := by
    rw [m2_F_lor_pairing, ← heH_fix, hJ_isom, ← m2_F_lor_pairing]
    have heH_ne : m2_F_lor eH ≠ 0 := by
      intro h0; have := congrArg Prod.fst h0; simp [m2_F_lor, eH] at this
    exact HGM.Core.CollarThinness.pairing_pos_of_future_timelike_null hx heH_fut heH_ne
  exact HGM.Core.CollarThinness.future_timelike_of_quadratic_pos_pairing_pos hq_pos heH_fut hpair_pos

private theorem m2_fut_closure (w : m2_G_coxeter.coxeterMatrix.Group)
    (hw : w ∈ Subgroup.closure ({m2_wX, m2_wJ} : Set m2_G_coxeter.coxeterMatrix.Group)) :
    (∀ x, m2_IsFut x → m2_IsFut (m2_ρ w x)) ∧ (∀ x, m2_IsFut x → m2_IsFut (m2_ρ w⁻¹ x)) := by
  have hXinv_isom : m2_X_W_inv.transpose * m2_G_W * m2_X_W_inv = m2_G_W := by
    ext i j; exact (by decide +kernel : ∀ i j : Fin 5, _ = _) i j
  refine Subgroup.closure_induction
    (p := fun w _ => (∀ x, m2_IsFut x → m2_IsFut (m2_ρ w x)) ∧
      (∀ x, m2_IsFut x → m2_IsFut (m2_ρ w⁻¹ x)))
    ?_ ?_ ?_ ?_ hw
  · rintro g (rfl | rfl)
    · refine ⟨fun x hx => by rw [m2_ρ_X]; exact m2_fut_X_step m2_X_W m2_mat_identities.2.2.1 (by decide) x hx,
        fun x hx => by rw [m2_ρ_Xinv]; exact m2_fut_X_step m2_X_W_inv hXinv_isom (by decide) x hx⟩
    · exact ⟨fun x hx => by rw [m2_ρ_J]; exact m2_fut_J x hx,
        fun x hx => by rw [m2_ρ_Jinv]; exact m2_fut_J x hx⟩
  · exact ⟨fun x hx => by simpa using hx, fun x hx => by simpa using hx⟩
  · intro a b _ _ ha hb
    exact ⟨fun x hx => by rw [map_mul, LinearEquiv.mul_apply]; exact ha.1 _ (hb.1 x hx),
      fun x hx => by rw [_root_.mul_inv_rev, map_mul, LinearEquiv.mul_apply]; exact hb.2 _ (ha.2 x hx)⟩
  · intro a _ ha
    exact ⟨ha.2, fun x hx => by simpa using ha.1 x hx⟩

/-- **Core Coxeter + mod-4 half-space theorem**: for every `w ∈ ⟨wX, wJ⟩ ≤ W = [3,4,3,4]`,
the image `m2_ρ w e₀` satisfies `q_W(m2_ρ w e₀, v) > 0` and `0 < (m2_F_lor (m2_ρ w e₀)).1`. -/
private theorem m2_orbit_halfspace_and_future (w : m2_G_coxeter.coxeterMatrix.Group)
    (hw : w ∈ Subgroup.closure ({m2_wX, m2_wJ} : Set m2_G_coxeter.coxeterMatrix.Group)) :
    0 < m2_qWR (m2_ρ w (fun j => (m2_e0_W j : ℝ))) (fun j => (m2_v_W j : ℝ)) ∧
      0 < (m2_F_lor (m2_ρ w (fun j => (m2_e0_W j : ℝ)))).1 := by
  have hequiv := HGM.Core.CoxeterTits.geomRepPullback_equiv m2_qWR m2_qWR_symm m2_alphaR
    m2_alphaR_diag m2_alphaR_off
  have hisom := HGM.Core.CoxeterTits.geomRepPullback_isometry m2_qWR m2_qWR_symm m2_alphaR
    m2_alphaR_diag m2_alphaR_off
  set u₀ : Fin 5 →₀ ℝ := m2_G_coxeter.geomRep m2_wV (Finsupp.single 2 1)
  have hu₀_eval : m2_evalF u₀ = fun j => (-m2_v_W j : ℝ) := by
    change Finsupp.linearCombination ℝ m2_alphaR u₀ = _
    rw [← hequiv]
    simpa [m2_ρ, Finsupp.linearCombination_single] using m2_ρ_wV
  have he0_fut : m2_IsFut (fun j => (m2_e0_W j : ℝ)) := by
    have hq_e0 : 0 < HGM.Lorentz.quadratic (m2_F_lor (fun j => (m2_e0_W j : ℝ))) := by
      change 0 < HGM.Lorentz.pairing _ _
      rw [m2_F_lor_pairing, m2_qWR_apply]
      simp [m2_e0_W]; norm_num
    rw [HGM.Lorentz.quadratic_eq] at hq_e0
    have h0_pos : 0 < (m2_F_lor (fun j => (m2_e0_W j : ℝ))).1 := by simp [m2_F_lor, m2_e0_W]
    change ‖(m2_F_lor (fun j => (m2_e0_W j : ℝ))).2‖ < (m2_F_lor (fun j => (m2_e0_W j : ℝ))).1
    nlinarith [norm_nonneg (m2_F_lor (fun j => (m2_e0_W j : ℝ))).2]
  have he0_cham : ∀ i : Fin 5, m2_qWR (fun j => (m2_e0_W j : ℝ)) (m2_alphaR i) < 0 := by
    intro i
    have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    fin_cases i <;>
      (simp only [m2_alphaR, m2_a_W, m2_e0_W, m2_qWR_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]; nlinarith)
  have hpos_w := ((m2_good_closure w hw).2 u₀ m2_good_u0).2.1
  have hpair_pos : 0 < m2_qWR (m2_ρ w (fun j => (m2_e0_W j : ℝ))) (fun j => (m2_v_W j : ℝ)) := by
    have h1 : m2_qWR (m2_ρ w (fun j => (m2_e0_W j : ℝ))) (fun j => (-m2_v_W j : ℝ)) =
        m2_qWR (fun j => (m2_e0_W j : ℝ)) (m2_evalF (m2_G_coxeter.geomRep w⁻¹ u₀)) := by
      change _ = m2_qWR _ (Finsupp.linearCombination ℝ m2_alphaR (m2_G_coxeter.geomRep w⁻¹ u₀))
      rw [← hequiv]
      change _ = m2_qWR _ (m2_ρ w⁻¹ (m2_evalF u₀))
      rw [hu₀_eval]
      calc m2_qWR (m2_ρ w (fun j => (m2_e0_W j : ℝ))) (fun j => (-m2_v_W j : ℝ))
          = m2_qWR (m2_ρ w⁻¹ (m2_ρ w (fun j => (m2_e0_W j : ℝ))))
              (m2_ρ w⁻¹ (fun j => (-m2_v_W j : ℝ))) := (hisom w⁻¹ _ _).symm
        _ = m2_qWR (fun j => (m2_e0_W j : ℝ)) (m2_ρ w⁻¹ (fun j => (-m2_v_W j : ℝ))) := by
            rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    have hneg_pair : m2_qWR (fun j => (m2_e0_W j : ℝ))
        (m2_evalF (m2_G_coxeter.geomRep w⁻¹ u₀)) < 0 := by
      have hlin : m2_qWR (fun j => (m2_e0_W j : ℝ)) (m2_evalF (m2_G_coxeter.geomRep w⁻¹ u₀)) =
          -(HGM.Core.CoxeterTits.GramData.dualEval
            (fun i => -m2_qWR (fun j => (m2_e0_W j : ℝ)) (m2_alphaR i))
            (m2_G_coxeter.geomRep w⁻¹ u₀)) := by
        set z := m2_G_coxeter.geomRep w⁻¹ u₀
        induction z using Finsupp.induction_linear with
        | zero => simp [HGM.Core.CoxeterTits.GramData.dualEval]
        | add a b ha hb => simp [map_add, ha, hb, HGM.Core.CoxeterTits.GramData.dualEval]; ring
        | single k r =>
          simp [m2_evalF, Finsupp.linearCombination_single,
            HGM.Core.CoxeterTits.GramData.dualEval_single, smul_eq_mul]
      rw [hlin]
      have hneg_root := HGM.Core.CoxeterTits.GramData.negRoot_of_neg_posRoot hpos_w
      have hlt := HGM.Core.CoxeterTits.GramData.dualEval_neg_of_pos_of_negRoot
        (fun i => neg_pos.mpr (he0_cham i)) hneg_root
      have hneg_eval : HGM.Core.CoxeterTits.GramData.dualEval
          (fun i => -m2_qWR (fun j => (m2_e0_W j : ℝ)) (m2_alphaR i))
          (-(m2_G_coxeter.geomRep w⁻¹ u₀)) =
          -(HGM.Core.CoxeterTits.GramData.dualEval
            (fun i => -m2_qWR (fun j => (m2_e0_W j : ℝ)) (m2_alphaR i))
            (m2_G_coxeter.geomRep w⁻¹ u₀)) := by
        simp [HGM.Core.CoxeterTits.GramData.dualEval]
      linarith
    have hneg_v : (fun j => (-m2_v_W j : ℝ)) = -(fun j => (m2_v_W j : ℝ)) := by ext j; simp
    rw [hneg_v, map_neg] at h1
    linarith
  have hfut_w : m2_IsFut (m2_ρ w (fun j => (m2_e0_W j : ℝ))) := (m2_fut_closure w hw).1 _ he0_fut
  have ht_pos : 0 < (m2_F_lor (m2_ρ w (fun j => (m2_e0_W j : ℝ)))).1 :=
    lt_of_le_of_lt (norm_nonneg _) hfut_w
  exact ⟨hpair_pos, ht_pos⟩

/-! ### Hurwitz arithmetic subgroup `Γ_pm = ⟨-I, X, J⟩ ≤ O(q_W)(ℤ⁵)` and collar thinness -/

private def m2_mkEquivQ (M Minv : Matrix (Fin 5) (Fin 5) ℤ) (h1 : M * Minv = 1) (h2 : Minv * M = 1) :
    (Fin 5 → ℚ) ≃ₗ[ℚ] (Fin 5 → ℚ) where
  toFun := (M.map (Int.castRingHom ℚ)).mulVec
  invFun := (Minv.map (Int.castRingHom ℚ)).mulVec
  map_add' x y := Matrix.mulVec_add _ x y
  map_smul' r x := Matrix.mulVec_smul _ r x
  left_inv x := by
    rw [Matrix.mulVec_mulVec]
    have hQ2 : Minv.map (Int.castRingHom ℚ) * M.map (Int.castRingHom ℚ) = 1 := by
      ext i j
      have hij := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun h2 i) j)
      simpa [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Matrix.one_apply] using hij
    rw [hQ2, Matrix.one_mulVec]
  right_inv x := by
    rw [Matrix.mulVec_mulVec]
    have hQ1 : M.map (Int.castRingHom ℚ) * Minv.map (Int.castRingHom ℚ) = 1 := by
      ext i j
      have hij := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun h1 i) j)
      simpa [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Matrix.one_apply] using hij
    rw [hQ1, Matrix.one_mulVec]

private def m2_X_Q : (Fin 5 → ℚ) ≃ₗ[ℚ] (Fin 5 → ℚ) :=
  m2_mkEquivQ m2_X_W m2_X_W_inv m2_mat_identities.1.1 m2_mat_identities.1.2

private def m2_J_Q : (Fin 5 → ℚ) ≃ₗ[ℚ] (Fin 5 → ℚ) :=
  m2_mkEquivQ m2_J_W m2_J_W m2_mat_identities.2.1 m2_mat_identities.2.1

private def m2_negI_Q : (Fin 5 → ℚ) ≃ₗ[ℚ] (Fin 5 → ℚ) := LinearEquiv.neg ℚ

private def m2_Λ_W : Submodule ℤ (Fin 5 → ℚ) :=
  Submodule.span ℤ (Set.range (fun i : Fin 5 => Pi.single i (1 : ℚ)))

private theorem m2_Λ_W_fg : m2_Λ_W.FG := Submodule.fg_span (Set.finite_range _)

private theorem m2_Λ_W_span : Submodule.span ℚ (m2_Λ_W : Set (Fin 5 → ℚ)) = ⊤ := by
  rw [eq_top_iff]; intro x _
  have hx : x = ∑ i : Fin 5, x i • Pi.single i (1 : ℚ) := by ext j; simp [Pi.single_apply]
  rw [hx]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span ⟨i, rfl⟩))

private theorem m2_mem_integralFormGroup (M Minv : Matrix (Fin 5) (Fin 5) ℤ)
    (h1 : M * Minv = 1) (h2 : Minv * M = 1) (hMisom : M.transpose * m2_G_W * M = m2_G_W) :
    m2_mkEquivQ M Minv h1 h2 ∈ HGM.integralFormGroup m2_qWQ m2_Λ_W := by
  have hpres : ∀ (A : Matrix (Fin 5) (Fin 5) ℤ) (a : Fin 5 → ℚ), a ∈ m2_Λ_W →
      (A.map (Int.castRingHom ℚ)).mulVec a ∈ m2_Λ_W := by
    intro A a ha
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy => by rw [Matrix.mulVec_add]; exact m2_Λ_W.add_mem hx hy)
      (fun r x _ hx => by
        rw [show (r : ℤ) • x = ((r : ℚ)) • x from rfl, Matrix.mulVec_smul]
        exact m2_Λ_W.smul_mem r hx) ha
    rintro _ ⟨j, rfl⟩
    have hcol : (A.map (Int.castRingHom ℚ)).mulVec (Pi.single j (1 : ℚ)) =
        ∑ i : Fin 5, (A i j : ℤ) • Pi.single i (1 : ℚ) := by
      ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨fun x y => ?_, fun a => ⟨fun ha => ?_, fun ha => hpres M a ha⟩⟩
  · have hMQ : (M.map (Int.castRingHom ℚ)).transpose * m2_G_W.map (Int.castRingHom ℚ) *
        M.map (Int.castRingHom ℚ) = m2_G_W.map (Int.castRingHom ℚ) := by
      ext i j
      have hij := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun hMisom i) j)
      simpa [Matrix.mul_apply, Int.cast_sum, Int.cast_mul] using hij
    simp only [m2_qWQ, m2_mkEquivQ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.toBilin'_apply']
    calc ((M.map (Int.castRingHom ℚ)).mulVec x) ⬝ᵥ
          ((m2_G_W.map (Int.castRingHom ℚ)).mulVec ((M.map (Int.castRingHom ℚ)).mulVec y))
        = (Matrix.vecMul x (M.map (Int.castRingHom ℚ)).transpose) ⬝ᵥ
            (((m2_G_W.map (Int.castRingHom ℚ)) * (M.map (Int.castRingHom ℚ))).mulVec y) := by
          rw [← Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ (((M.map (Int.castRingHom ℚ)).transpose *
            m2_G_W.map (Int.castRingHom ℚ) * M.map (Int.castRingHom ℚ)).mulVec y) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.mul_assoc]
      _ = x ⬝ᵥ ((m2_G_W.map (Int.castRingHom ℚ)).mulVec y) := by rw [hMQ]
  · have hinv : (Minv.map (Int.castRingHom ℚ)).mulVec ((M.map (Int.castRingHom ℚ)).mulVec a) = a :=
      (m2_mkEquivQ M Minv h1 h2).left_inv a
    have hmem := hpres Minv _ ha
    change (Minv.map (Int.castRingHom ℚ)).mulVec ((M.map (Int.castRingHom ℚ)).mulVec a) ∈ m2_Λ_W at hmem
    rwa [hinv] at hmem

private theorem m2_X_Q_mem : m2_X_Q ∈ HGM.integralFormGroup m2_qWQ m2_Λ_W :=
  m2_mem_integralFormGroup m2_X_W m2_X_W_inv m2_mat_identities.1.1 m2_mat_identities.1.2
    m2_mat_identities.2.2.1

private theorem m2_J_Q_mem : m2_J_Q ∈ HGM.integralFormGroup m2_qWQ m2_Λ_W :=
  m2_mem_integralFormGroup m2_J_W m2_J_W m2_mat_identities.2.1 m2_mat_identities.2.1
    m2_mat_identities.2.2.2.1

private theorem m2_negI_Q_mem : m2_negI_Q ∈ HGM.integralFormGroup m2_qWQ m2_Λ_W := by
  refine ⟨fun x y => by simp [m2_negI_Q], fun a => ⟨fun ha => ?_, fun ha => m2_Λ_W.neg_mem ha⟩⟩
  simpa [m2_negI_Q] using m2_Λ_W.neg_mem ha

private def m2_gX : HGM.integralFormGroup m2_qWQ m2_Λ_W := ⟨m2_X_Q, m2_X_Q_mem⟩
private def m2_gJ : HGM.integralFormGroup m2_qWQ m2_Λ_W := ⟨m2_J_Q, m2_J_Q_mem⟩
private def m2_gNeg : HGM.integralFormGroup m2_qWQ m2_Λ_W := ⟨m2_negI_Q, m2_negI_Q_mem⟩

private def m2_Γ_pm : Subgroup (HGM.integralFormGroup m2_qWQ m2_Λ_W) :=
  Subgroup.closure {m2_gNeg, m2_gX, m2_gJ}

private noncomputable def m2_ι : (Fin 5 → ℚ) →ₗ[ℚ] (Fin 5 → ℝ) where
  toFun x i := (x i : ℝ)
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp [Rat.smul_def]

private noncomputable def m2_extR :
    ((Fin 5 → ℚ) ≃ₗ[ℚ] (Fin 5 → ℚ)) →* ((Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ)) where
  toFun L :=
    let M : Matrix (Fin 5) (Fin 5) ℝ := (LinearMap.toMatrix' L.toLinearMap).map (Rat.castHom ℝ)
    let Minv : Matrix (Fin 5) (Fin 5) ℝ := (LinearMap.toMatrix' L.symm.toLinearMap).map (Rat.castHom ℝ)
    { toFun := M.mulVec
      invFun := Minv.mulVec
      map_add' := fun x y => Matrix.mulVec_add _ x y
      map_smul' := fun r x => Matrix.mulVec_smul _ r x
      left_inv := fun x => by
        rw [Matrix.mulVec_mulVec]
        have h1 : Minv * M = 1 := by
          have hQ1 : LinearMap.toMatrix' L.symm.toLinearMap * LinearMap.toMatrix' L.toLinearMap = 1 := by
            rw [← LinearMap.toMatrix'_mul, Module.End.mul_eq_comp, LinearEquiv.comp_coe,
              LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
          ext i j
          have hij := congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hQ1 i) j)
          by_cases h : i = j <;> simpa [M, Minv, Matrix.mul_apply, Matrix.one_apply, h] using hij
        rw [h1, Matrix.one_mulVec]
      right_inv := fun x => by
        rw [Matrix.mulVec_mulVec]
        have h1 : M * Minv = 1 := by
          have hQ1 : LinearMap.toMatrix' L.toLinearMap * LinearMap.toMatrix' L.symm.toLinearMap = 1 := by
            rw [← LinearMap.toMatrix'_mul, Module.End.mul_eq_comp, LinearEquiv.comp_coe,
              LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
          ext i j
          have hij := congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hQ1 i) j)
          by_cases h : i = j <;> simpa [M, Minv, Matrix.mul_apply, Matrix.one_apply, h] using hij
        rw [h1, Matrix.one_mulVec] }
  map_one' := by
    ext x i
    simp [LinearMap.toMatrix'_id, Matrix.mulVec, dotProduct, Matrix.one_apply]
  map_mul' L₁ L₂ := by
    ext x i
    have hmul : (LinearMap.toMatrix' (L₁ * L₂).toLinearMap).map (Rat.castHom ℝ) =
        (LinearMap.toMatrix' L₁.toLinearMap).map (Rat.castHom ℝ) *
          (LinearMap.toMatrix' L₂.toLinearMap).map (Rat.castHom ℝ) := by
      have hQ1 : LinearMap.toMatrix' (L₁ * L₂).toLinearMap =
          LinearMap.toMatrix' L₁.toLinearMap * LinearMap.toMatrix' L₂.toLinearMap := by
        rw [← LinearMap.toMatrix'_mul]; rfl
      rw [hQ1]; ext r c; simp [Matrix.mul_apply]
    change ((LinearMap.toMatrix' (L₁ * L₂).toLinearMap).map (Rat.castHom ℝ)).mulVec x i = _
    rw [hmul, ← Matrix.mulVec_mulVec]; rfl

private theorem m2_extR_X : m2_extR m2_X_Q = m2_ρ m2_wX := by
  ext x i
  have hX_ext : m2_extR m2_X_Q x = m2_matR m2_X_W x := by
    have hM : LinearMap.toMatrix' m2_X_Q.toLinearMap = m2_X_W.map (Int.castRingHom ℚ) := by
      ext r c; simp [LinearMap.toMatrix'_apply, m2_X_Q, m2_mkEquivQ, Matrix.mulVec, dotProduct,
        Pi.single_apply]
    ext k; change ((LinearMap.toMatrix' m2_X_Q.toLinearMap).map (Rat.castHom ℝ)).mulVec x k = _
    rw [hM]; simp [m2_matR, Matrix.mulVec, dotProduct]
  rw [hX_ext, m2_ρ_X]

private theorem m2_extR_J : m2_extR m2_J_Q = m2_ρ m2_wJ := by
  ext x i
  have hJ_ext : m2_extR m2_J_Q x = m2_matR m2_J_W x := by
    have hM : LinearMap.toMatrix' m2_J_Q.toLinearMap = m2_J_W.map (Int.castRingHom ℚ) := by
      ext r c; simp [LinearMap.toMatrix'_apply, m2_J_Q, m2_mkEquivQ, Matrix.mulVec, dotProduct,
        Pi.single_apply]
    ext k; change ((LinearMap.toMatrix' m2_J_Q.toLinearMap).map (Rat.castHom ℝ)).mulVec x k = _
    rw [hM]; simp [m2_matR, Matrix.mulVec, dotProduct]
  rw [hJ_ext, m2_ρ_J]

private theorem m2_extR_neg (x : Fin 5 → ℝ) : m2_extR m2_negI_Q x = -x := by
  have hM : LinearMap.toMatrix' m2_negI_Q.toLinearMap = -(1 : Matrix (Fin 5) (Fin 5) ℚ) := by
    ext r c; simp [LinearMap.toMatrix'_apply, m2_negI_Q, Matrix.one_apply, Pi.single_apply]
  ext k; change ((LinearMap.toMatrix' m2_negI_Q.toLinearMap).map (Rat.castHom ℝ)).mulVec x k = _
  rw [hM]; simp [Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite (Rat.cast : ℚ → ℝ)]

private def m2_IsPmCox (γ : HGM.integralFormGroup m2_qWQ m2_Λ_W) : Prop :=
  ∃ (ε : Bool) (w : m2_G_coxeter.coxeterMatrix.Group),
    w ∈ Subgroup.closure ({m2_wX, m2_wJ} : Set m2_G_coxeter.coxeterMatrix.Group) ∧
    ∀ x, m2_extR γ.val x = if ε then m2_ρ w x else -(m2_ρ w x)

private theorem m2_Γ_pm_decomp (γ : HGM.integralFormGroup m2_qWQ m2_Λ_W) (hγ : γ ∈ m2_Γ_pm) :
    m2_IsPmCox γ := by
  have hγ' : γ ∈ Subgroup.closure ({m2_gNeg, m2_gX, m2_gJ} : Set (HGM.integralFormGroup m2_qWQ m2_Λ_W)) := hγ
  refine Subgroup.closure_induction (p := fun g _ => m2_IsPmCox g) ?_ ?_ ?_ ?_ hγ'
  · intro g hg
    rcases hg with rfl | rfl | rfl
    · refine ⟨false, 1, Subgroup.one_mem _, fun x => ?_⟩
      change m2_extR m2_negI_Q x = -(m2_ρ 1 x)
      rw [m2_extR_neg, map_one]; rfl
    · refine ⟨true, m2_wX, Subgroup.subset_closure (by simp), fun x => ?_⟩
      change m2_extR m2_X_Q x = m2_ρ m2_wX x
      rw [m2_extR_X]
    · refine ⟨true, m2_wJ, Subgroup.subset_closure (by simp), fun x => ?_⟩
      change m2_extR m2_J_Q x = m2_ρ m2_wJ x
      rw [m2_extR_J]
  · exact ⟨true, 1, Subgroup.one_mem _, fun x => by simp⟩
  · rintro a b _ _ ⟨εa, wa, hwa, ha⟩ ⟨εb, wb, hwb, hb⟩
    refine ⟨!(xor εa εb), wa * wb, Subgroup.mul_mem _ hwa hwb, fun x => ?_⟩
    change m2_extR (a.val * b.val) x = _
    rw [map_mul, LinearEquiv.mul_apply, hb x, ha]
    cases εa <;> cases εb <;> simp [map_neg]
  · rintro a _ ⟨εa, wa, hwa, ha⟩
    refine ⟨εa, wa⁻¹, Subgroup.inv_mem _ hwa, fun x => ?_⟩
    have h1 : m2_extR a.val (if εa then m2_ρ wa⁻¹ x else -(m2_ρ wa⁻¹ x)) = x := by
      rw [ha]; cases εa <;> simp [map_neg]
    change m2_extR a.val⁻¹ x = _
    calc m2_extR a.val⁻¹ x
        = m2_extR a.val⁻¹ (m2_extR a.val (if εa then m2_ρ wa⁻¹ x else -(m2_ρ wa⁻¹ x))) := by rw [h1]
      _ = if εa then m2_ρ wa⁻¹ x else -(m2_ρ wa⁻¹ x) := by
        rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

/-- The signed Hurwitz subgroup `±Γ = ⟨-I, X, J⟩ ≤ O(q_W)(ℤ⁵)` has infinite index. -/
private theorem m2_Γ_pm_index_eq_zero : m2_Γ_pm.index = 0 := by
  have hext : ∀ (g : (Fin 5 → ℚ) ≃ₗ[ℚ] (Fin 5 → ℚ)) (x : Fin 5 → ℚ),
      m2_extR g (m2_ι x) = m2_ι (g x) := by
    intro g x
    ext i
    have hgx : g x = (LinearMap.toMatrix' g.toLinearMap).mulVec x := by
      rw [LinearMap.toMatrix'_mulVec]; rfl
    change ((LinearMap.toMatrix' g.toLinearMap).map (Rat.castHom ℝ)).mulVec (fun j => (x j : ℝ)) i =
      (g x i : ℝ)
    rw [hgx]; simp [Matrix.mulVec, dotProduct]
  have hdense : DenseRange (fun x : Fin 5 → ℚ => m2_F_lor (m2_ι x)) := by
    have hd_pi : DenseRange (fun x : Fin 5 → ℚ => m2_ι x) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    let eLor := m2_F_lor.toContinuousLinearEquiv
    exact eLor.surjective.denseRange.comp hd_pi eLor.continuous
  let U : Set (ℝ × EuclideanSpace ℝ (Fin 4)) :=
    {z | 0 < z.1 ∧ HGM.Lorentz.pairing z (m2_F_lor (fun j => (m2_v_W j : ℝ))) < 0}
  have hU_open : IsOpen U := by
    refine IsOpen.inter (isOpen_lt continuous_const continuous_fst) ?_
    have hcont : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 4) =>
        HGM.Lorentz.pairing z (m2_F_lor (fun j => (m2_v_W j : ℝ)))) := by
      unfold HGM.Lorentz.pairing
      exact (continuous_fst.mul continuous_const).sub
        (continuous_snd.inner continuous_const)
    exact isOpen_lt hcont continuous_const
  have hU_cone : ∀ c : ℝ, 0 < c → ∀ z ∈ U, c • z ∈ U := by
    intro c hc z ⟨h1, h2⟩
    refine ⟨mul_pos hc h1, ?_⟩
    have hpair : HGM.Lorentz.pairing (c • z) (m2_F_lor (fun j => (m2_v_W j : ℝ))) =
        c * HGM.Lorentz.pairing z (m2_F_lor (fun j => (m2_v_W j : ℝ))) := by
      unfold HGM.Lorentz.pairing
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
      ring
    rw [hpair]; exact mul_neg_of_pos_of_neg hc h2
  let yR : Fin 5 → ℝ := fun j => (m2_y_null_W j : ℝ)
  have huStar_mem : m2_F_lor yR ∈ U := by
    refine ⟨by simp [m2_F_lor, yR, m2_y_null_W], ?_⟩
    rw [m2_F_lor_pairing, m2_qWR_apply]
    simp [yR, m2_y_null_W, m2_v_W]; norm_num
  have huStar_ne : m2_F_lor yR ≠ 0 := by
    intro h0; have := congrArg Prod.fst h0; simp [m2_F_lor, yR, m2_y_null_W] at this
  have huStar_null : HGM.Lorentz.quadratic (m2_F_lor yR) = 0 := by
    change HGM.Lorentz.pairing _ _ = 0
    rw [m2_F_lor_pairing, m2_qWR_apply]
    simp [yR, m2_y_null_W]; norm_num
  have huStar_fut : m2_F_lor yR ∈ HGM.Lorentz.futureCone := by
    rw [HGM.Lorentz.mem_futureCone]
    have hq := huStar_null
    rw [HGM.Lorentz.quadratic_eq] at hq
    have h1 : 0 ≤ (m2_F_lor yR).1 := by simp [m2_F_lor, yR, m2_y_null_W]
    nlinarith [norm_nonneg (m2_F_lor yR).2]
  let e0Q : Fin 5 → ℚ := fun j => (m2_e0_W j : ℚ)
  have he0_timelike : ‖(m2_F_lor (m2_ι e0Q)).2‖ < (m2_F_lor (m2_ι e0Q)).1 := by
    have hι : m2_ι e0Q = fun j => (m2_e0_W j : ℝ) := by ext j; simp [m2_ι, e0Q]
    rw [hι]
    have hq_e0 : 0 < HGM.Lorentz.quadratic (m2_F_lor (fun j => (m2_e0_W j : ℝ))) := by
      change 0 < HGM.Lorentz.pairing _ _
      rw [m2_F_lor_pairing, m2_qWR_apply]; simp [m2_e0_W]; norm_num
    rw [HGM.Lorentz.quadratic_eq] at hq_e0
    have h0_pos : 0 < (m2_F_lor (fun j => (m2_e0_W j : ℝ))).1 := by simp [m2_F_lor, m2_e0_W]
    nlinarith [norm_nonneg (m2_F_lor (fun j => (m2_e0_W j : ℝ))).2]
  have havoid : ∀ γ : m2_Γ_pm, m2_F_lor (m2_extR γ.val.val (m2_ι e0Q)) ∉ U := by
    intro ⟨γ, hγ⟩
    obtain ⟨ε, w, hw, hact⟩ := m2_Γ_pm_decomp γ hγ
    have hinv := m2_orbit_halfspace_and_future w hw
    have hι : m2_ι e0Q = fun j => (m2_e0_W j : ℝ) := by ext j; simp [m2_ι, e0Q]
    rw [hι, hact]
    cases ε
    · simp only [Bool.false_eq_true, ↓reduceIte, map_neg, U, Set.mem_setOf_eq, Prod.fst_neg, not_and]
      intro hlt; linarith [hinv.2]
    · simp only [↓reduceIte, U, Set.mem_setOf_eq, m2_F_lor_pairing, not_and, not_lt]
      intro _; exact hinv.1.le
  exact HGM.Core.CollarThinness.orbit_avoids_collar_index_eq_zero (hm := by decide)
    m2_qWQ m2_qWQ_symm m2_qWQ_nondegenerate (by simp)
    m2_Λ_W m2_Λ_W_fg m2_Λ_W_span m2_ι m2_F_lor
    (fun x y => by rw [m2_F_lor_pairing, m2_qWR_apply, m2_qWQ_apply]; simp [m2_ι])
    hdense m2_extR hext U hU_open hU_cone
    (m2_F_lor yR) huStar_mem huStar_ne huStar_fut huStar_null
    m2_Γ_pm e0Q he0_timelike havoid

/-- Helper 1: exact orbit moments `Q(e, X^k e) = 2 + k` and `δ = polyOfVec ![1, -1, 0, 0, 1, -1]`
for `M_2(3, 5)`. -/
private theorem m2_orbit_moments (h : (FMSParam.M2 3 5).Admissible) :
    let T := FMSParam.toTriple h
    (polyOfVec (![1, -1, 0, 0, 1, -1] : Fin 6 → ℤ)).map (Int.castRingHom ℝ) = T.delta ∧
      ∀ (k : ℕ) (hk : k < 5),
        T.orthogonalForm T.e ((T.system.X ^ k) T.e) = ((![2, 3, 4, 5, 6] : Fin 5 → ℤ) ⟨k, hk⟩ : ℝ) := by
  intro T
  have hodd : Odd T.d := h.odd_dim
  let q_vec : Fin 5 → ℤ := ![2, 3, 4, 5, 6]
  let d_vec : Fin 6 → ℤ := ![1, -1, 0, 0, 1, -1]
  let n_vec : Fin 6 → ℤ := ![1, 2, 1, 1, 2, 1]
  have hΔ : (polyOfVec d_vec).map (Int.castRingHom ℝ) = T.delta := by
    have hZ : (FMSParam.M2 3 5).gInt.comp (-X) = polyOfVec d_vec := by
      simp [FMSParam.gInt, FMSParam.qInt, FMSParam.kappa2, polyOfVec, d_vec,
        Fin.sum_univ_six, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp]; ring
    rw [← hZ, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
      ← FMSParam.toTriple_g_eq_map h]; rfl
  refine ⟨hΔ, ?_⟩
  have hN : (polyOfVec n_vec).map (Int.castRingHom ℝ) = -(T.f.comp (-X)) := by
    have hZ : -(FMSParam.M2 3 5).fInt.comp (-X) = polyOfVec n_vec := by
      simp [FMSParam.fInt, FMSParam.pInt, FMSParam.kappa1, geomSum, altSum, Nat.odd_iff,
        polyOfVec, n_vec, Fin.sum_univ_six, Finset.sum_range_succ, Polynomial.mul_comp,
        Polynomial.sub_comp, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.one_comp]; ring
    rw [← hZ, Polynomial.map_neg, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
      ← FMSParam.toTriple_f_eq_map h]
  have hdel_mul_1W : (T.delta : PowerSeries ℝ) * (1 + T.functionSeries) =
      ((T.delta + -(T.f.comp (-X)) : ℝ[X]) : PowerSeries ℝ) := by
    have hnu : T.nu = -1 := hodd.neg_one_pow
    have hdelW : (T.delta : PowerSeries ℝ) * T.functionSeries =
        ((-(T.f.comp (-X)) : ℝ[X]) : PowerSeries ℝ) := by
      rw [HGM.Triple.functionSeries, mul_left_comm,
        PowerSeries.mul_inv_cancel _ (by rw [T.delta_series_constantCoeff]; exact one_ne_zero),
        mul_one]
      congr 1; simp [hnu]
    rw [mul_add, mul_one, hdelW, Polynomial.coe_add]
  have hrec : ∀ k : Fin 5,
      ∑ j : Fin (k.val + 1), d_vec ⟨j.val, by omega⟩ * q_vec ⟨k.val - j.val, by omega⟩ =
        d_vec ⟨k.val, by omega⟩ + n_vec ⟨k.val, by omega⟩ := by
    decide +kernel
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hcoeff_eq := congrArg (PowerSeries.coeff k) hdel_mul_1W
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (T.delta : PowerSeries ℝ) *
          PowerSeries.coeff j (1 + T.functionSeries)),
      Polynomial.coeff_coe, Polynomial.coeff_add] at hcoeff_eq
    have hTdel : ∀ (j : ℕ), (hj : j ≤ 5) → T.delta.coeff j = (d_vec ⟨j, by omega⟩ : ℝ) := by
      intro j hj; rw [← hΔ, Polynomial.coeff_map, coeff_polyOfVec, dif_pos hj]; simp
    have hTN : (-(T.f.comp (-X))).coeff k = (n_vec ⟨k, by omega⟩ : ℝ) := by
      rw [← hN, Polynomial.coeff_map, coeff_polyOfVec, dif_pos (by omega : k ≤ 5)]; simp
    have hsum_split :
        (∑ j ∈ Finset.range (k + 1),
          PowerSeries.coeff j (T.delta : PowerSeries ℝ) *
            PowerSeries.coeff (k - j) (1 + T.functionSeries)) =
        T.orthogonalForm T.e ((T.system.X ^ k) T.e) +
          ∑ j : Fin k, (d_vec ⟨j.val + 1, by omega⟩ : ℝ) * (q_vec ⟨k - (j.val + 1), by omega⟩ : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ]
      congr 1
      · rw [Fin.val_zero, Nat.sub_zero, Polynomial.coeff_coe, hTdel 0 (by omega),
          show d_vec ⟨0, by omega⟩ = 1 from rfl, Int.cast_one, one_mul,
          orthogonalForm_e_X_pow T hodd k]
      · apply Finset.sum_congr rfl; intro j _
        rw [Fin.val_succ, Polynomial.coeff_coe, hTdel (j.val + 1) (by omega),
          ← orthogonalForm_e_X_pow T hodd (k - (j.val + 1)), ih (k - (j.val + 1)) (by omega) (by omega)]
    have hrecR : (q_vec ⟨k, hk⟩ : ℝ) +
        ∑ j : Fin k, (d_vec ⟨j.val + 1, by omega⟩ : ℝ) * (q_vec ⟨k - (j.val + 1), by omega⟩ : ℝ) =
        (d_vec ⟨k, by omega⟩ : ℝ) + (n_vec ⟨k, by omega⟩ : ℝ) := by
      have hr := congrArg (Int.cast : ℤ → ℝ) (hrec ⟨k, hk⟩)
      push_cast at hr; rw [Fin.sum_univ_succ] at hr
      simpa only [Fin.val_zero, Nat.sub_zero, show d_vec ⟨0, by omega⟩ = 1 from rfl,
        Int.cast_one, one_mul, Fin.val_succ] using hr
    rw [hsum_split, hTdel k (by omega), hTN] at hcoeff_eq
    linarith

set_option maxHeartbeats 400000 in
/-- Helper 2: rational isometry `Φ : T.rationalStates ≃ₗ[ℚ] (Fin 5 → ℚ)` intertwining `A` and `B`
with `J_Q * X_Q` and `(-I) * X_Q`. -/
private theorem m2_orbit_isometry (h : (FMSParam.M2 3 5).Admissible) :
    let T := FMSParam.toTriple h
    let P := (FMSParam.M2 3 5).pInt
    let Q := (FMSParam.M2 3 5).qInt
    let hP : P.map (Int.castRingHom ℝ) = T.p.poly := FMSParam.toTriple_p_map h
    let hQ : Q.map (Int.castRingHom ℝ) = T.q.poly := FMSParam.toTriple_q_map h
    let Pq := P.map (Int.castRingHom ℚ)
    let Qq := Q.map (Int.castRingHom ℚ)
    let hPq : Pq.map (Rat.castHom ℝ) = T.p.poly := (HGM.Triple.intPolynomial_map_rat_real P).trans hP
    let hQq : Qq.map (Rat.castHom ℝ) = T.q.poly := (HGM.Triple.intPolynomial_map_rat_real Q).trans hQ
    let hA_mem : T.system.A ∈ T.modelGeneratedGroup := Subgroup.subset_closure (by simp)
    let hB_mem : T.system.B ∈ T.modelGeneratedGroup := Subgroup.subset_closure (by simp)
    ∃ Φ : T.rationalStates ≃ₗ[ℚ] (Fin 5 → ℚ),
      (∀ u v : T.rationalStates, m2_qWQ (Φ u) (Φ v) = T.integralOrthogonalForm P Q hP hQ u v) ∧
      HGM.linearAutConj Φ (T.rationalModelHom Pq Qq hPq hQq ⟨T.system.A, hA_mem⟩) = m2_J_Q * m2_X_Q ∧
      HGM.linearAutConj Φ (T.rationalModelHom Pq Qq hPq hQq ⟨T.system.B, hB_mem⟩) = m2_negI_Q * m2_X_Q := by
  intro T P Q hP hQ Pq Qq hPq hQq hA_mem hB_mem
  have hodd : Odd T.d := h.odd_dim
  let q_vec : Fin 5 → ℤ := ![2, 3, 4, 5, 6]
  let d_vec : Fin 6 → ℤ := ![1, -1, 0, 0, 1, -1]
  obtain ⟨hΔ0, hq_val⟩ := m2_orbit_moments h
  have hΔ : (polyOfVec d_vec).map (Int.castRingHom ℝ) = T.delta := hΔ0
  have hb_rat : ∀ k : ℕ, T.RationalSequence ((T.system.X ^ k) T.e) := by
    intro k
    have hpow : (T.system.X ^ k) T.e = (((-1 : ℚ) ^ k : ℚ) : ℝ) • ((T.system.B ^ k) T.e) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ' T.system.X, pow_succ' T.system.B, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
          ih, map_smul, HGM.RankOneSystem.B_apply, smul_neg, ← neg_smul]
        congr 1; push_cast; ring
    have hBk : T.RationalSequence ((T.system.B ^ k) T.e) :=
      T.modelGroup_preserves_rational Pq Qq hPq hQq _ (T.modelGeneratedGroup.pow_mem hB_mem k)
        (T.e_rational Pq Qq hPq hQq)
    rw [hpow]; exact T.rationalStates.smul_mem ((-1 : ℚ) ^ k) hBk
  let b : Fin 5 → T.rationalStates := fun k => ⟨(T.system.X ^ k.val) T.e, hb_rat k.val⟩
  have hGram_b : ∀ i j : Fin 5,
      T.integralOrthogonalForm P Q hP hQ (b i) (b j) = (orbGramMat q_vec i j : ℚ) := by
    intro i j
    apply Rat.cast_injective (α := ℝ)
    rw [T.integralOrthogonalForm_cast P Q hP hQ (b i) (b j)]
    change T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
      ((q_vec ⟨Int.natAbs ((i.val : ℤ) - (j.val : ℤ)), by omega⟩ : ℤ) : ℝ)
    rcases le_or_gt i.val j.val with hij | hji
    · have hpow : (T.system.X ^ j.val) T.e = (T.system.X ^ i.val) ((T.system.X ^ (j.val - i.val)) T.e) := by
        rw [← LinearEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hij]
      rw [hpow, orthogonalForm_X_pow, hq_val (j.val - i.val) (by omega)]
      congr 2; exact Fin.ext (by dsimp only; omega)
    · rw [orthogonalForm_symm T hodd]
      have hpow : (T.system.X ^ i.val) T.e = (T.system.X ^ j.val) ((T.system.X ^ (i.val - j.val)) T.e) := by
        rw [← LinearEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hji.le]
      rw [hpow, orthogonalForm_X_pow, hq_val (i.val - j.val) (by omega)]
      congr 2; exact Fin.ext (by dsimp only; omega)
  let M_Q : Matrix (Fin 5) (Fin 5) ℚ := m2_M_orb_W.map (Int.castRingHom ℚ)
  let Minv_Q : Matrix (Fin 5) (Fin 5) ℚ := (1 / 2 : ℚ) • m2_M_orb_W_inv2.map (Int.castRingHom ℚ)
  have hM_mul_inv : M_Q * Minv_Q = 1 := by
    ext i j
    have hij := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun m2_mat_identities.2.2.2.2.1.1 i) j)
    have hsum : ∑ k : Fin 5, (m2_M_orb_W i k : ℚ) * (m2_M_orb_W_inv2 k j : ℚ) =
        if i = j then 2 else 0 := by
      simpa [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Matrix.one_apply] using hij
    simp only [M_Q, Minv_Q, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.map_apply, Int.coe_castRingHom, Matrix.one_apply]
    have hfac : (∑ x : Fin 5, (m2_M_orb_W i x : ℚ) * (1 / 2 * (m2_M_orb_W_inv2 x j : ℚ))) =
        (1 / 2 : ℚ) * ∑ x : Fin 5, (m2_M_orb_W i x : ℚ) * (m2_M_orb_W_inv2 x j : ℚ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [hfac, hsum]; split_ifs <;> norm_num
  have hinv_mul_M : Minv_Q * M_Q = 1 := by
    ext i j
    have hij := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun m2_mat_identities.2.2.2.2.1.2 i) j)
    have hsum : ∑ k : Fin 5, (m2_M_orb_W_inv2 i k : ℚ) * (m2_M_orb_W k j : ℚ) =
        if i = j then 2 else 0 := by
      simpa [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Matrix.one_apply] using hij
    simp only [M_Q, Minv_Q, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.map_apply, Int.coe_castRingHom, Matrix.one_apply]
    have hfac : (∑ x : Fin 5, 1 / 2 * (m2_M_orb_W_inv2 i x : ℚ) * (m2_M_orb_W x j : ℚ)) =
        (1 / 2 : ℚ) * ∑ x : Fin 5, (m2_M_orb_W_inv2 i x : ℚ) * (m2_M_orb_W x j : ℚ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [hfac, hsum]; split_ifs <;> norm_num
  have hM_isom : ∀ x y : Fin 5 → ℚ,
      m2_qWQ (M_Q.mulVec x) (M_Q.mulVec y) =
        dotProduct x (((orbGramMat q_vec).map (Int.castRingHom ℚ)).mulVec y) := by
    intro x y
    have hMtGM : M_Q.transpose * m2_G_W.map (Int.castRingHom ℚ) * M_Q =
        (orbGramMat q_vec).map (Int.castRingHom ℚ) := by
      ext i j
      have hij := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun m2_mat_identities.2.2.2.2.2.2.1 i) j)
      simpa [M_Q, Matrix.mul_apply, Int.cast_sum, Int.cast_mul] using hij
    simp only [m2_qWQ, Matrix.toBilin'_apply']
    calc (M_Q.mulVec x) ⬝ᵥ ((m2_G_W.map (Int.castRingHom ℚ)).mulVec (M_Q.mulVec y))
        = (Matrix.vecMul x M_Q.transpose) ⬝ᵥ ((m2_G_W.map (Int.castRingHom ℚ) * M_Q).mulVec y) := by
          rw [← Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ ((M_Q.transpose * m2_G_W.map (Int.castRingHom ℚ) * M_Q).mulVec y) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.mul_assoc]
      _ = x ⬝ᵥ (((orbGramMat q_vec).map (Int.castRingHom ℚ)).mulVec y) := by rw [hMtGM]
  have hb_linIndep : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ∀ j : Fin 5, m2_qWQ (M_Q.mulVec c) (M_Q.mulVec (Pi.single j 1)) = 0 := by
      intro j
      rw [hM_isom]
      have hpair := congrArg (fun v => T.integralOrthogonalForm P Q hP hQ v (b j)) hc
      dsimp only at hpair
      rw [map_zero, LinearMap.zero_apply, map_sum, LinearMap.sum_apply] at hpair
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hGram_b] at hpair
      have hdot : dotProduct c (((orbGramMat q_vec).map (Int.castRingHom ℚ)).mulVec (Pi.single j 1)) =
          ∑ i : Fin 5, c i * (orbGramMat q_vec i j : ℚ) := by
        simp [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.single_apply]
      rw [hdot, hpair]
    have hMc0 : M_Q.mulVec c = 0 := by
      apply m2_qWQ_nondegenerate.1
      intro y
      have hy : y = ∑ j : Fin 5, (Minv_Q.mulVec y j) • M_Q.mulVec (Pi.single j 1) := by
        calc y = M_Q.mulVec (Minv_Q.mulVec y) := by
                rw [Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
          _ = M_Q.mulVec (∑ j : Fin 5, (Minv_Q.mulVec y j) • Pi.single j 1) := by
                congr 1; ext k; simp [Pi.single_apply]
          _ = ∑ j : Fin 5, (Minv_Q.mulVec y j) • M_Q.mulVec (Pi.single j 1) := by
                rw [Matrix.mulVec_sum]; apply Finset.sum_congr rfl; intro j _; rw [Matrix.mulVec_smul]
      rw [hy, map_sum]
      simp only [map_smul, smul_eq_mul, h0, mul_zero, Finset.sum_const_zero]
    have hc_eq : c = 0 := by
      calc c = Minv_Q.mulVec (M_Q.mulVec c) := by
              rw [Matrix.mulVec_mulVec, hinv_mul_M, Matrix.one_mulVec]
        _ = 0 := by rw [hMc0, Matrix.mulVec_zero]
    intro i; exact congrFun hc_eq i
  have hb_span : Submodule.span ℚ (Set.range b) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hb_linIndep, Fintype.card_fin, T.rationalStates_finrank Qq hQq]
    rfl
  let Φ_inv : (Fin 5 → ℚ) →ₗ[ℚ] T.rationalStates :=
    { toFun := fun y => ∑ k : Fin 5, (Minv_Q.mulVec y k) • b k
      map_add' := fun x y => by
        simp only [Matrix.mulVec_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.smul_sum, smul_smul] }
  have hΦ_inv_col : ∀ k : Fin 5, Φ_inv (M_Q.mulVec (Pi.single k 1)) = b k := by
    intro k
    dsimp [Φ_inv]
    rw [Matrix.mulVec_mulVec, hinv_mul_M, Matrix.one_mulVec]
    simp [Pi.single_apply]
  have hΦ_inv_inj : Function.Injective Φ_inv := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h0 := Fintype.linearIndependent_iff.mp hb_linIndep _ hy
    have hMinvy : Minv_Q.mulVec y = 0 := funext h0
    calc y = M_Q.mulVec (Minv_Q.mulVec y) := by
            rw [Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
      _ = 0 := by rw [hMinvy, Matrix.mulVec_zero]
  have hΦ_inv_surj : Function.Surjective Φ_inv := by
    intro v
    have hv : v ∈ Submodule.span ℚ (Set.range b) := hb_span ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ⟨0, map_zero _⟩
      (fun x y _ _ ⟨ux, hux⟩ ⟨uy, huy⟩ => ⟨ux + uy, by rw [map_add, hux, huy]⟩)
      (fun r x _ ⟨ux, hux⟩ => ⟨r • ux, by rw [map_smul, hux]⟩) hv
    rintro _ ⟨k, rfl⟩
    exact ⟨M_Q.mulVec (Pi.single k 1), hΦ_inv_col k⟩
  let Φ : T.rationalStates ≃ₗ[ℚ] (Fin 5 → ℚ) := (LinearEquiv.ofBijective Φ_inv ⟨hΦ_inv_inj, hΦ_inv_surj⟩).symm
  have hΦ_b : ∀ k : Fin 5, Φ (b k) = M_Q.mulVec (Pi.single k 1) := fun k => by
    apply hΦ_inv_inj
    change Φ_inv (Φ (b k)) = Φ_inv (M_Q.mulVec (Pi.single k 1))
    rw [hΦ_inv_col]
    exact (LinearEquiv.ofBijective Φ_inv ⟨hΦ_inv_inj, hΦ_inv_surj⟩).apply_symm_apply (b k)
  have hΦ_isom : ∀ u v : T.rationalStates,
      m2_qWQ (Φ u) (Φ v) = T.integralOrthogonalForm P Q hP hQ u v := by
    intro u v
    have hΦ_inv_isom : ∀ x y : Fin 5 → ℚ,
        T.integralOrthogonalForm P Q hP hQ (Φ_inv x) (Φ_inv y) = m2_qWQ x y := by
      intro x y
      set vx := Minv_Q.mulVec x
      set vy := Minv_Q.mulVec y
      have hx : x = M_Q.mulVec vx := by rw [Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
      have hy : y = M_Q.mulVec vy := by rw [Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
      have hfx : Φ_inv x = ∑ i : Fin 5, vx i • b i := rfl
      have hfy : Φ_inv y = ∑ j : Fin 5, vy j • b j := rfl
      rw [hfx, hfy, hx, hy, hM_isom]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        hGram_b, dotProduct, Matrix.mulVec, Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    have := hΦ_inv_isom (Φ u) (Φ v)
    have h1 : Φ_inv (Φ u) = u := (LinearEquiv.ofBijective Φ_inv ⟨hΦ_inv_inj, hΦ_inv_surj⟩).apply_symm_apply u
    have h2 : Φ_inv (Φ v) = v := (LinearEquiv.ofBijective Φ_inv ⟨hΦ_inv_inj, hΦ_inv_surj⟩).apply_symm_apply v
    rw [h1, h2] at this
    exact this.symm
  have hX_b : ∀ j : Fin 5, T.system.X (b j).val =
      ∑ i : Fin 5, ((orbXMat d_vec i j : ℤ) : ℝ) • (b i).val := by
    intro j
    by_cases hj : j.val + 1 < 5
    · simp only [orbXMat, Matrix.of_apply, if_pos hj, Int.cast_ite, Int.cast_one, Int.cast_zero,
        ite_smul, one_smul, zero_smul]
      rw [Finset.sum_eq_single (⟨j.val + 1, hj⟩ : Fin 5)]
      · simp [b, pow_succ', LinearEquiv.mul_apply]
      · intro i _ hne; have : i.val ≠ j.val + 1 := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hj4 : j.val = 4 := by omega
      have hX5 : T.system.X (b j).val = (T.system.X ^ 5) T.e := by
        dsimp [b]; rw [← LinearEquiv.mul_apply, ← pow_succ', hj4]
      rw [hX5]
      have hann := congrArg (fun f : T.ModelSpace →ₗ[ℝ] T.ModelSpace => f T.e) (aeval_delta_X_eq_zero T)
      dsimp only at hann
      rw [← hΔ, polyOfVec, Polynomial.map_sum, map_sum, LinearMap.sum_apply, LinearMap.zero_apply] at hann
      have hterm : ∀ i : Fin 6,
          (Polynomial.aeval T.system.X.toLinearMap
            ((C (d_vec i) * X ^ i.val).map (Int.castRingHom ℝ))) T.e =
          (d_vec i : ℝ) • ((T.system.X ^ i.val) T.e) := fun i => by
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
          Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
          linearEquiv_toLinearMap_pow_apply, Int.coe_castRingHom]
      simp_rw [hterm] at hann
      rw [Fin.sum_univ_castSucc] at hann
      have hlast : d_vec (Fin.last 5) = -1 := rfl
      simp only [Fin.val_last, hlast, Int.cast_neg, Int.cast_one, neg_one_smul] at hann
      have hsol : (T.system.X ^ 5) T.e = ∑ i : Fin 5, (d_vec ⟨i.val, by omega⟩ : ℝ) • (b i).val :=
        (add_neg_eq_zero.mp hann).symm
      rw [hsol]; apply Finset.sum_congr rfl; intro i _; simp [orbXMat, if_neg hj]
  have hU_b : ∀ j : Fin 5, T.system.U (b j).val =
      ∑ i : Fin 5, ((orbUMat q_vec i j : ℤ) : ℝ) • (b i).val := by
    intro j
    have hUapp : T.system.U (b j).val = (b j).val - (q_vec j : ℝ) • (b ⟨0, by decide⟩).val := by
      have h1 := T.system.U_apply (b j).val
      have hφ : T.system.φ (b j).val = -T.system.μ (b j).val := rfl
      have hmu : T.system.μ (b j).val = T.orthogonalForm T.e (b j).val := (T.orthogonalForm_e_left _).symm
      rw [h1, hφ, hmu, T.system_e, neg_smul, ← sub_eq_add_neg, hq_val j.val j.isLt]; rfl
    rw [hUapp]
    simp only [orbUMat, Matrix.of_apply, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
      sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    congr 1
    rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin 5)]
    · simp
    · intro i _ hne; have : i.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hcol_span : ∀ y : Fin 5 → ℚ,
      y ∈ Submodule.span ℚ (Set.range (fun k : Fin 5 => M_Q.mulVec (Pi.single k 1))) := by
    intro y
    have hdecomp : y = ∑ k : Fin 5, (Minv_Q.mulVec y k) • M_Q.mulVec (Pi.single k 1) := by
      calc y = M_Q.mulVec (Minv_Q.mulVec y) := by
              rw [Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
        _ = M_Q.mulVec (∑ k : Fin 5, (Minv_Q.mulVec y k) • Pi.single k 1) := by
              congr 1; ext i; simp [Pi.single_apply]
        _ = ∑ k : Fin 5, (Minv_Q.mulVec y k) • M_Q.mulVec (Pi.single k 1) := by
              rw [Matrix.mulVec_sum]; apply Finset.sum_congr rfl; intro k _; rw [Matrix.mulVec_smul]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let ratHom := T.rationalModelHom Pq Qq hPq hQq
  let E := HGM.linearAutConj Φ
  have hconj_B : E (ratHom ⟨T.system.B, hB_mem⟩) = m2_negI_Q * m2_X_Q := by
    apply LinearEquiv.ext
    intro y
    refine Submodule.span_induction ?_ (by simp)
      (fun x₁ x₂ _ _ h₁ h₂ => by rw [map_add, map_add, h₁, h₂])
      (fun r x _ hx => by rw [map_smul, map_smul, hx]) (hcol_span y)
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [← hΦ_b j, HGM.linearAutConj_apply, LinearEquiv.symm_apply_apply]
    apply hΦ_inv_inj
    have h1 : Φ_inv (Φ (ratHom ⟨T.system.B, hB_mem⟩ (b j))) = ratHom ⟨T.system.B, hB_mem⟩ (b j) :=
      (LinearEquiv.ofBijective Φ_inv ⟨hΦ_inv_inj, hΦ_inv_surj⟩).apply_symm_apply _
    rw [h1]
    apply Subtype.ext
    change T.system.B (b j).val = (Φ_inv ((m2_negI_Q * m2_X_Q) (Φ (b j)))).val
    rw [HGM.RankOneSystem.B_apply, hX_b j, hΦ_b j]
    have hXQ_col : (m2_negI_Q * m2_X_Q) (M_Q.mulVec (Pi.single j 1)) =
        M_Q.mulVec (-(((orbXMat d_vec).map (Int.castRingHom ℚ)).mulVec (Pi.single j 1))) := by
      change -((m2_X_W.map (Int.castRingHom ℚ)).mulVec (M_Q.mulVec (Pi.single j 1))) = _
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
      congr 1
      have hXM : m2_X_W.map (Int.castRingHom ℚ) * M_Q =
          M_Q * (orbXMat d_vec).map (Int.castRingHom ℚ) := by
        ext r c
        have hrc := congrArg (Int.cast : ℤ → ℚ)
          (congrFun (congrFun m2_mat_identities.2.2.2.2.2.2.2.1 r) c)
        simpa [M_Q, Matrix.mul_apply, Int.cast_sum, Int.cast_mul] using hrc
      rw [hXM]
    rw [hXQ_col]
    dsimp [Φ_inv]
    rw [Matrix.mulVec_mulVec, hinv_mul_M, Matrix.one_mulVec]
    simp only [Submodule.coe_sum, SetLike.val_smul, Pi.neg_apply, neg_smul,
      Finset.sum_neg_distrib, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine congrArg (-·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [← Rat.cast_smul_eq_qsmul ℝ]; simp
  have hU_mem : T.system.U ∈ T.modelGeneratedGroup := by
    have hUeq : T.system.U = T.system.A * T.system.B⁻¹ := by
      rw [HGM.PingPong.A_eq_U_mul_B]; group
    rw [hUeq]; exact T.modelGeneratedGroup.mul_mem hA_mem (T.modelGeneratedGroup.inv_mem hB_mem)
  have hconj_U : E (ratHom ⟨T.system.U, hU_mem⟩) = m2_negI_Q * m2_J_Q := by
    apply LinearEquiv.ext
    intro y
    refine Submodule.span_induction ?_ (by simp)
      (fun x₁ x₂ _ _ h₁ h₂ => by rw [map_add, map_add, h₁, h₂])
      (fun r x _ hx => by rw [map_smul, map_smul, hx]) (hcol_span y)
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [← hΦ_b j, HGM.linearAutConj_apply, LinearEquiv.symm_apply_apply]
    apply hΦ_inv_inj
    have h1 : Φ_inv (Φ (ratHom ⟨T.system.U, hU_mem⟩ (b j))) = ratHom ⟨T.system.U, hU_mem⟩ (b j) :=
      (LinearEquiv.ofBijective Φ_inv ⟨hΦ_inv_inj, hΦ_inv_surj⟩).apply_symm_apply _
    rw [h1]
    apply Subtype.ext
    change T.system.U (b j).val = (Φ_inv ((m2_negI_Q * m2_J_Q) (Φ (b j)))).val
    rw [hU_b j, hΦ_b j]
    have hJQ_col : (m2_negI_Q * m2_J_Q) (M_Q.mulVec (Pi.single j 1)) =
        M_Q.mulVec (((orbUMat q_vec).map (Int.castRingHom ℚ)).mulVec (Pi.single j 1)) := by
      change -((m2_J_W.map (Int.castRingHom ℚ)).mulVec (M_Q.mulVec (Pi.single j 1))) = _
      rw [Matrix.mulVec_mulVec, ← Matrix.neg_mulVec, Matrix.mulVec_mulVec]
      have hJM : -(m2_J_W.map (Int.castRingHom ℚ)) * M_Q =
          M_Q * (orbUMat q_vec).map (Int.castRingHom ℚ) := by
        ext r c
        have hrc := congrArg (Int.cast : ℤ → ℚ)
          (congrFun (congrFun m2_mat_identities.2.2.2.2.2.2.2.2 r) c)
        simpa [M_Q, Matrix.mul_apply, Int.cast_sum, Int.cast_mul] using hrc
      rw [← Matrix.neg_mul, hJM]
    rw [hJQ_col]
    dsimp [Φ_inv]
    rw [Matrix.mulVec_mulVec, hinv_mul_M, Matrix.one_mulVec]
    simp only [Submodule.coe_sum, SetLike.val_smul, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Rat.cast_smul_eq_qsmul ℝ]; simp
  have hconj_A : E (ratHom ⟨T.system.A, hA_mem⟩) = m2_J_Q * m2_X_Q := by
    have hAeq : (⟨T.system.A, hA_mem⟩ : T.modelGeneratedGroup) =
        ⟨T.system.U, hU_mem⟩ * ⟨T.system.B, hB_mem⟩ :=
      Subtype.ext (HGM.PingPong.A_eq_U_mul_B T.system)
    rw [hAeq, map_mul, map_mul, hconj_U, hconj_B]
    ext x; simp [m2_negI_Q, map_neg]
  exact ⟨Φ, hΦ_isom, hconj_A, hconj_B⟩

private theorem mem_of_closure_two {G H : Type*} [Group G] [Group H] {a b : G}
    (f : Subgroup.closure ({a, b} : Set G) →* H) (K : Subgroup H)
    (ha : f ⟨a, Subgroup.subset_closure (by simp)⟩ ∈ K)
    (hb : f ⟨b, Subgroup.subset_closure (by simp)⟩ ∈ K)
    (g : Subgroup.closure ({a, b} : Set G)) : f g ∈ K := by
  rcases g with ⟨g, hg⟩
  refine Subgroup.closure_induction (p := fun g hg => f ⟨g, hg⟩ ∈ K) ?_ ?_ ?_ ?_ hg
  · rintro x (rfl | rfl)
    · exact ha
    · exact hb
  · dsimp only
    have h1 : (⟨1, Subgroup.one_mem _⟩ : Subgroup.closure ({a, b} : Set G)) = 1 := rfl
    rw [h1, map_one]; exact K.one_mem
  · intro x y hx hy hx' hy'
    dsimp only
    have hmul : (⟨x * y, Subgroup.mul_mem _ hx hy⟩ : Subgroup.closure ({a, b} : Set G)) =
        ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [hmul, map_mul]; exact K.mul_mem hx' hy'
  · intro x hx hx'
    dsimp only
    have hinv : (⟨x⁻¹, Subgroup.inv_mem _ hx⟩ : Subgroup.closure ({a, b} : Set G)) =
        (⟨x, hx⟩)⁻¹ := rfl
    rw [hinv, map_inv]; exact K.inv_mem hx'

/-- **Unconditional thinness of `M_2(3, 5)`** via the 24-cell honeycomb `[3, 4, 3, 4]` and the
mod-4 short-mirror obstruction. -/
theorem thin_M2_3_5 (h : (FMSParam.M2 3 5).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M2 3 5).pInt (FMSParam.M2 3 5).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  let T := FMSParam.toTriple h
  let P := (FMSParam.M2 3 5).pInt
  let Q := (FMSParam.M2 3 5).qInt
  have hP : P.map (Int.castRingHom ℝ) = T.p.poly := FMSParam.toTriple_p_map h
  have hQ : Q.map (Int.castRingHom ℝ) = T.q.poly := FMSParam.toTriple_q_map h
  have hdense := (FMSParam.lorentzian_and_zariski_dense h).2.2
  let Pq := P.map (Int.castRingHom ℚ)
  let Qq := Q.map (Int.castRingHom ℚ)
  have hPq : Pq.map (Rat.castHom ℝ) = T.p.poly := (HGM.Triple.intPolynomial_map_rat_real P).trans hP
  have hQq : Qq.map (Rat.castHom ℝ) = T.q.poly := (HGM.Triple.intPolynomial_map_rat_real Q).trans hQ
  obtain ⟨Φ, hΦ_isom, hconj_A, hconj_B⟩ := m2_orbit_isometry h
  let ratHom := T.rationalModelHom Pq Qq hPq hQq
  let E := HGM.linearAutConj Φ
  let Γ_amb : Subgroup ((Fin 5 → ℚ) ≃ₗ[ℚ] (Fin 5 → ℚ)) :=
    m2_Γ_pm.map (HGM.integralFormGroup m2_qWQ m2_Λ_W).subtype
  have hneg_amb : m2_negI_Q ∈ Γ_amb :=
    ⟨m2_gNeg, Subgroup.subset_closure (by simp), rfl⟩
  have hX_amb : m2_X_Q ∈ Γ_amb :=
    ⟨m2_gX, Subgroup.subset_closure (by simp), rfl⟩
  have hJ_amb : m2_J_Q ∈ Γ_amb :=
    ⟨m2_gJ, Subgroup.subset_closure (by simp), rfl⟩
  have hmem_amb : ∀ g : T.modelGeneratedGroup, E (ratHom g) ∈ Γ_amb :=
    mem_of_closure_two (E.toMonoidHom.comp ratHom) Γ_amb
      (by change E (ratHom ⟨T.system.A, _⟩) ∈ Γ_amb; rw [hconj_A]; exact Γ_amb.mul_mem hJ_amb hX_amb)
      (by change E (ratHom ⟨T.system.B, _⟩) ∈ Γ_amb; rw [hconj_B]; exact Γ_amb.mul_mem hneg_amb hX_amb)
  have hstab : ∀ g : T.modelGeneratedGroup, E (ratHom g) ∈ HGM.integralFormGroup m2_qWQ m2_Λ_W := by
    intro g
    rcases hmem_amb g with ⟨γ, _, hγ⟩
    rw [← hγ]; exact γ.2
  let φ : T.modelGeneratedGroup →* HGM.integralFormGroup m2_qWQ m2_Λ_W :=
    { toFun := fun g => ⟨E (ratHom g), hstab g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g₁ g₂ => Subtype.ext (by simp) }
  have hle : φ.range ≤ m2_Γ_pm := by
    rintro _ ⟨g, rfl⟩
    rcases hmem_amb g with ⟨γ, hγ_pm, hγ_eq⟩
    have hEq : φ g = γ := Subtype.ext hγ_eq.symm
    rw [hEq]; exact hγ_pm
  have hidx : φ.range.index = 0 := by
    by_contra hne
    have hpm_ne : m2_Γ_pm.index ≠ 0 := by
      have hmul := Subgroup.relIndex_mul_index hle
      intro h0
      rw [h0, mul_zero] at hmul
      exact hne hmul.symm
    exact hpm_ne m2_Γ_pm_index_eq_zero
  exact thin_of_rational_isometry_index_eq_zero T P Q hP hQ hdense
    m2_qWQ Φ hΦ_isom m2_Λ_W m2_Λ_W_fg m2_Λ_W_span hstab hidx

end M2ThreeFiveProof

end HGM.Lorentzian

