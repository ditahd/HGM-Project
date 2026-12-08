import HGM.Extras.MinusArcs.Angles
import HGM.Extras.MinusArcs.PartialFractions
import HGM.Core.Reversible.RankOne
import HGM.Core.Reversible.ConeSystems
import HGM.Core.Reversible.Separation
import HGM.Core.Reversible.Realization
import HGM.Core.Reversible.ObservationFiniteOrder
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Fintype.Fin

/-!
# Spectral coordinates and flag cones for minus floors

The algebraic coordinate construction and the seven-condition cone reduction
from the minus-arc flag construction, Lemmas `lem:spectral`, `lem:structure`,
`lem:compensation`, and `lem:decoupling`. Only the minus-floor design is used.
-/

noncomputable section

namespace HGM.Dwork

abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev Coordinates (m : ℕ) := Vec m × Vec m

variable {m : ℕ}

/-- Multiplication by a function of the spectral node. -/
def diagonal (a : Vec m) : Vec m →ₗ[ℝ] Vec m where
  toFun x i := a i * x i
  map_add' x y := by ext i; simp only [Pi.add_apply]; ring
  map_smul' c x := by ext i; simp only [Pi.smul_apply, smul_eq_mul,RingHom.id_apply]; ring

/-- The observed pairing of a spectral function with a vector. -/
def dotForm (a : Vec m) : Module.Dual ℝ (Vec m) where
  toFun x := ∑ i, a i * x i
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm _ c]
    rw [Finset.mul_sum]

/-- Sum of the spectral coordinates. -/
def total : Module.Dual ℝ (Vec m) := dotForm (fun _ => 1)

@[simp] theorem diagonal_apply (a x : Vec m) (i : Fin m) : diagonal a x i = a i * x i := rfl
@[simp] theorem dotForm_apply (a x : Vec m) : dotForm a x = ∑ i, a i * x i := rfl
@[simp] theorem total_apply (x : Vec m) : total x = ∑ i, x i := by simp only [total, dotForm_apply, one_mul]

@[simp] theorem total_diagonal (a x : Vec m) : total (diagonal a x) = dotForm a x := by
  simp only [total_apply,dotForm_apply,diagonal_apply]

/-- The actual spectral shift block, with node weight `a=2+2 cos θ`. -/
def spectralX (a : Vec m) : Coordinates m ≃ₗ[ℝ] Coordinates m where
  toFun v := (-v.1 - diagonal a v.2, v.1 + diagonal (a-1) v.2)
  invFun v := (diagonal (a-1) v.1 + diagonal a v.2, -v.1-v.2)
  left_inv v := by ext i <;> simp [diagonal] <;> ring
  right_inv v := by ext i <;> simp [diagonal] <;> ring
  map_add' v z := by ext i <;> simp [diagonal] <;> ring
  map_smul' c v := by ext i <;> simp [diagonal]; ring

/-- Signed reversal in odd/even spectral coordinates. -/
def spectralE : Coordinates m ≃ₗ[ℝ] Coordinates m where
  toFun v := (-v.1,v.1+v.2)
  invFun v := (-v.1,v.1+v.2)
  left_inv v := by ext i <;> simp
  right_inv v := by ext i <;> simp
  map_add' v z := by ext i <;> simp <;> ring
  map_smul' c v := by ext i <;> simp

@[simp] theorem spectralX_apply (a : Vec m) (v : Coordinates m) :
    spectralX a v = (-v.1-diagonal a v.2, v.1+diagonal (a-1) v.2) := rfl
@[simp] theorem spectralX_symm_apply (a : Vec m) (v : Coordinates m) :
    (spectralX a).symm v = (diagonal (a-1) v.1+diagonal a v.2,-v.1-v.2) := rfl
@[simp] theorem spectralE_apply (v : Coordinates m) : spectralE v = (-v.1,v.1+v.2) := rfl

/-- Current observation is the sum of the even coordinates. -/
def spectralC : Module.Dual ℝ (Coordinates m) := total.comp (LinearMap.snd ℝ _ _)

/-- The rank-one floor system, constructed from the spectral weights.
The normalization is supplied by the partial-fraction sum of the explicit
weights; no cone or positivity assumption appears here. -/
def spectralSystem (a eps : Vec m) (heps : total eps = 1) : RankOneSystem (Coordinates m) where
  ν := 1
  ν_sq := by norm_num
  X := spectralX a
  E := spectralE
  e := (0,eps)
  c := spectralC
  E_involutive v := by ext i <;> simp
  reverse v := by ext i <;> simp [diagonal] <;> ring
  c_E v := by
    change total (v.1+v.2) = -total (-v.1-v.2)
    simp only [map_add,map_neg,map_sub]
    ring
  c_e := heps
  E_e := by ext i <;> simp

@[simp] theorem spectralSystem_c (a eps : Vec m) (heps : total eps = 1) (v : Coordinates m) :
    (spectralSystem a eps heps).c v = total v.2 := rfl

@[simp] theorem spectralSystem_h (a eps : Vec m) (heps : total eps = 1) (v : Coordinates m) :
    (spectralSystem a eps heps).h v = -total (v.1+v.2) := by
  change total (-v.1-v.2) = -total (v.1+v.2)
  simp only [map_neg,map_sub,map_add]
  ring

@[simp] theorem spectralSystem_phi (a eps : Vec m) (heps : total eps = 1) (v : Coordinates m) :
    (spectralSystem a eps heps).φ v = total v.1 := by
  rw [RankOneSystem.φ_apply,spectralSystem_c,spectralSystem_h,map_add]
  ring

@[simp] theorem spectralSystem_U (a eps : Vec m) (heps : total eps = 1) (v : Coordinates m) :
    (spectralSystem a eps heps).U v = (v.1,v.2+total v.1 • eps) := by
  rw [RankOneSystem.U_apply,spectralSystem_phi]
  change v + total v.1 • (0,eps) = _
  ext i <;> simp

/-- The maps `M_{H,G}` from the spectral-coordinate construction. -/
def rankOneMap (eps H G : Vec m) : Vec m →ₗ[ℝ] Vec m :=
  diagonal H + (dotForm G).smulRight eps

@[simp] theorem rankOneMap_apply (eps H G x : Vec m) :
    rankOneMap eps H G x = diagonal H x + dotForm G x • eps := rfl

/-- The adding-node decomposition used by the flag induction,
`lem:structure`(e). -/
 theorem rankOneMap_add_node (old f H G x : Vec m) :
    rankOneMap (old+f) H G x = rankOneMap old H G x + dotForm G x • f := by
  simp only [rankOneMap_apply, smul_add]
  abel

/-- The same exact identity for a telescoping interval of inserted nodes. -/
 theorem rankOneMap_change_seed (old new H G x : Vec m) :
    rankOneMap new H G x = rankOneMap old H G x + dotForm G x • (new-old) := by
  simp only [rankOneMap_apply,smul_sub]
  abel

def weights (θ : Fin m → ℝ) : Vec m := fun i => w (θ i)
def uVector (θ : Fin m → ℝ) (k : ℤ) : Vec m := fun i => U k (θ i)
def dVector (θ : Fin m → ℝ) (k : ℤ) : Vec m := fun i => D k (θ i)

/-- The exact right side of the manuscript's formula for `X^k`. -/
def shiftFormula (θ : Fin m → ℝ) (k : ℤ) (v : Coordinates m) : Coordinates m :=
  (-diagonal (dVector θ (k-1)) v.1 - diagonal (weights θ * uVector θ k) v.2,
    diagonal (uVector θ k) v.1 + diagonal (dVector θ k) v.2)

 theorem shiftFormula_succ (θ : Fin m → ℝ) (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi)
    (k : ℤ) (v : Coordinates m) :
    spectralX (weights θ) (shiftFormula θ k v) = shiftFormula θ (k+1) v := by
  rw [spectralX_apply]
  ext i <;> simp only [shiftFormula,weights,uVector,dVector,diagonal_apply,
    Pi.neg_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.one_apply,add_sub_cancel_right]
  · have hdp : D (k-1) (θ i) = w (θ i)*U k (θ i)-D k (θ i) := by
      linarith [D_add_D_prev k (hθ i)]
    have hup : U (k+1) (θ i) = D k (θ i)-U k (θ i) := by
      linarith [D_eq_U_add_U_succ k (hθ i)]
    rw [hdp,hup]
    ring
  · have hdp : D (k-1) (θ i) = w (θ i)*U k (θ i)-D k (θ i) := by
      linarith [D_add_D_prev k (hθ i)]
    have hup : U (k+1) (θ i) = D k (θ i)-U k (θ i) := by
      linarith [D_eq_U_add_U_succ k (hθ i)]
    have hD : D (k+1) (θ i) = (w (θ i)-2)*D k (θ i)-D (k-1) (θ i) := by
      linarith [D_recurrence k (θ i)]
    rw [hup,hD,hdp]
    ring

 theorem shiftFormula_pred (θ : Fin m → ℝ) (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi)
    (k : ℤ) (v : Coordinates m) :
    (spectralX (weights θ)).symm (shiftFormula θ k v) = shiftFormula θ (k-1) v := by
  rw [spectralX_symm_apply]
  ext i <;> simp only [shiftFormula,weights,uVector,dVector,diagonal_apply,
    Pi.neg_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.one_apply]
  · have hum : U (k-1) (θ i) = D (k-1) (θ i)-U k (θ i) := by
      have h := D_eq_U_add_U_succ (k-1) (hθ i)
      rw [sub_add_cancel] at h
      linarith
    have hDm : D (k-1-1) (θ i) = (w (θ i)-2)*D (k-1) (θ i)-D k (θ i) := by
      have h := D_recurrence (k-1) (θ i)
      rw [sub_add_cancel] at h
      linarith
    have hD : D k (θ i) = w (θ i)*U k (θ i)-D (k-1) (θ i) := by
      linarith [D_add_D_prev k (hθ i)]
    rw [hum,hDm,hD]
    ring
  · have hum : U (k-1) (θ i) = D (k-1) (θ i)-U k (θ i) := by
      have h := D_eq_U_add_U_succ (k-1) (hθ i)
      rw [sub_add_cancel] at h
      linarith
    have hD : D k (θ i) = w (θ i)*U k (θ i)-D (k-1) (θ i) := by
      linarith [D_add_D_prev k (hθ i)]
    rw [hum,hD]
    ring

/-- The actual bilateral shift power, proved from the trigonometric
recurrences, including negative powers. -/
 theorem spectralX_zpow (θ : Fin m → ℝ) (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi)
    (k : ℤ) (v : Coordinates m) :
    (spectralX (weights θ) ^ k) v = shiftFormula θ k v := by
  induction k using Int.induction_on with
  | zero =>
    ext i <;> simp [shiftFormula,weights,uVector,dVector,diagonal,U_zero,D_zero (hθ i),D_neg_one (hθ i)]
  | succ n ih =>
    rw [show (n : ℤ)+1 = 1+(n : ℤ) by omega,zpow_add,LinearEquiv.mul_apply,zpow_one,ih]
    simpa only [add_comm] using shiftFormula_succ θ hθ n v
  | pred n ih =>
    rw [show -(n : ℤ)-1 = -1+ -(n : ℤ) by omega,zpow_add,LinearEquiv.mul_apply,zpow_neg_one]
    change (spectralX (weights θ)).symm ((spectralX (weights θ) ^ (-(n : ℤ))) v) = _
    rw [ih]
    convert shiftFormula_pred θ hθ (-(n : ℤ)) v using 1; congr 1; omega

/-- The sequence represented by the odd/even spectral coordinates. -/
def coordinateSequence (θ : Fin m → ℝ) (v : Coordinates m) (n : ℤ) : ℝ :=
  dotForm (uVector θ n) v.1 + dotForm (dVector θ n) v.2

 theorem spectral_observation (θ : Fin m → ℝ) (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi)
    (eps : Vec m) (heps : total eps = 1) (v : Coordinates m) (n : ℤ) :
    (spectralSystem (weights θ) eps heps).c
      (((spectralSystem (weights θ) eps heps).X ^ n) v) = coordinateSequence θ v n := by
  change total (((spectralX (weights θ) ^ n) v).2) = _
  rw [spectralX_zpow θ hθ]
  simp only [shiftFormula,map_add,coordinateSequence,total_apply,dotForm_apply,diagonal_apply]

 theorem shiftFormula_E (θ : Fin m → ℝ) (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi)
    (k : ℤ) (v : Coordinates m) :
    shiftFormula θ k (spectralE v) =
      (-(diagonal (dVector θ k) v.1 + diagonal (weights θ * uVector θ k) v.2),
        diagonal (uVector θ (k+1)) v.1 + diagonal (dVector θ k) v.2) := by
  ext i <;> simp only [shiftFormula,spectralE_apply,weights,uVector,dVector,diagonal_apply,
    Pi.neg_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  · have hdp : D (k-1) (θ i) = w (θ i)*U k (θ i)-D k (θ i) := by
      linarith [D_add_D_prev k (hθ i)]
    rw [hdp]
    ring
  · have hup : U (k+1) (θ i) = D k (θ i)-U k (θ i) := by
      linarith [D_eq_U_add_U_succ k (hθ i)]
    rw [hup]
    ring

 theorem spectral_h_shift (θ : Fin m → ℝ) (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi)
    (eps : Vec m) (heps : total eps = 1) (v : Coordinates m) (k : ℤ) :
    (spectralSystem (weights θ) eps heps).h
      (((spectralSystem (weights θ) eps heps).X ^ k) v) =
      dotForm (uVector θ (k-1)) v.1 + dotForm (dVector θ (k-1)) v.2 := by
  rw [spectralSystem_h]
  change -total (((spectralX (weights θ) ^ k) v).1 +
    ((spectralX (weights θ) ^ k) v).2) = _
  rw [spectralX_zpow θ hθ,←map_neg]
  have hvec : -((shiftFormula θ k v).1 + (shiftFormula θ k v).2) =
      diagonal (uVector θ (k-1)) v.1 + diagonal (dVector θ (k-1)) v.2 := by
    ext i
    simp only [shiftFormula,weights,uVector,dVector,diagonal_apply,Pi.neg_apply,
      Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    have hum : U (k-1) (θ i) = D (k-1) (θ i)-U k (θ i) := by
      have h := D_eq_U_add_U_succ (k-1) (hθ i)
      rw [sub_add_cancel] at h
      linarith
    have hD : D k (θ i) = w (θ i)*U k (θ i)-D (k-1) (θ i) := by
      linarith [D_add_D_prev k (hθ i)]
    rw [hum,hD]
    ring
  rw [hvec,map_add,total_diagonal,total_diagonal]

/-- The first `r` spectral nodes in a fixed ambient coordinate space. -/
def prefixSet (θ : Fin m → ℝ) (r : ℕ) : Finset ℝ := by
  classical
  exact (Finset.univ.filter (fun i : Fin m => i.val < r)).image θ

/-- The explicit manuscript weights, extended by zero in the ambient flag. -/
def prefixEpsilon (θ : Fin m → ℝ) (r : ℕ) : Vec m :=
  fun i => epsilon (prefixSet θ r) (θ i)

/-- The new even generator at the `(s+1)`st insertion. -/
def flagF (θ : Fin m → ℝ) (s : Fin m) : Vec m :=
  prefixEpsilon θ (s.val+1) - prefixEpsilon θ s.val

/-- The compensating even generator. It is included only when `w_s<1`. -/
def flagG (θ : Fin m → ℝ) (s : Fin m) : Vec m :=
  w (θ s) • prefixEpsilon θ (s.val+1) - flagF θ s

/-- The exact finite set `G^e_r` from the source. -/
def evenGenerators (θ : Fin m → ℝ) (r : ℕ) : Finset (Vec m) := by
  classical
  exact (Finset.univ.filter (fun s : Fin m => s.val < r)).image (flagF θ) ∪
    (Finset.univ.filter (fun s : Fin m => s.val < r ∧ w (θ s) < 1)).image (flagG θ)

/-- The exact finite set of odd generators `w U_k v`. -/
def oddGenerators (θ : Fin m → ℝ) (r N : ℕ) : Finset (Vec m) := by
  classical
  exact (Finset.Icc 1 (N-1)).biUnion (fun k =>
    (evenGenerators θ r).image (diagonal (fun i => w (θ i) * U (k : ℤ) (θ i))))

def evenFlagCone (θ : Fin m → ℝ) (r : ℕ) : PointedCone ℝ (Vec m) :=
  PointedCone.span ℝ (evenGenerators θ r : Set (Vec m))

def oddFlagCone (θ : Fin m → ℝ) (r N : ℕ) : PointedCone ℝ (Vec m) :=
  PointedCone.span ℝ (oddGenerators θ r N : Set (Vec m))

/-- The product polynomial `rho_s`, using zero-based node indices. -/
def rho (θ : Fin m → ℝ) (s : Fin m) (y : ℝ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < s.val), (1-w (θ i)/y)

/-- The exact facet functional `lambda_s`. -/
def facet (θ : Fin m → ℝ) (s : Fin m) : Module.Dual ℝ (Vec m) :=
  dotForm (fun i => rho θ s (w (θ i)))

/-- Support in the first `r` coordinates. -/
def PrefixSupported (r : ℕ) (v : Vec m) : Prop := ∀ i : Fin m, r ≤ i.val → v i = 0

 theorem prefixSet_mono (θ : Fin m → ℝ) {r s : ℕ} (hrs : r ≤ s) :
    prefixSet θ r ⊆ prefixSet θ s := by
  classical
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ i, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hrs⟩, rfl⟩

 theorem prefixSet_mem_iff (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (r : ℕ) (i : Fin m) : θ i ∈ prefixSet θ r ↔ i.val < r := by
  classical
  constructor
  · intro hi
    obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hi
    have hji := hinj heq
    simpa only [hji] using (Finset.mem_filter.mp hj).2
  · intro hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩,rfl⟩

 theorem prefixEpsilon_supported (θ : Fin m → ℝ) (hinj : Function.Injective θ) (r : ℕ) :
    PrefixSupported r (prefixEpsilon θ r) := by
  intro i hi
  apply epsilon_of_not_mem
  rw [prefixSet_mem_iff θ hinj]
  omega

 theorem flagF_supported (θ : Fin m → ℝ) (hinj : Function.Injective θ) (s : Fin m) :
    PrefixSupported (s.val+1) (flagF θ s) := by
  intro i hi
  change prefixEpsilon θ (s.val+1) i - prefixEpsilon θ s.val i = 0
  rw [prefixEpsilon_supported θ hinj (s.val+1) i hi,
    prefixEpsilon_supported θ hinj s.val i (by omega), sub_self]

 theorem flagG_supported (θ : Fin m → ℝ) (hinj : Function.Injective θ) (s : Fin m) :
    PrefixSupported (s.val+1) (flagG θ s) := by
  intro i hi
  change w (θ s) * prefixEpsilon θ (s.val+1) i - flagF θ s i = 0
  rw [prefixEpsilon_supported θ hinj (s.val+1) i hi, flagF_supported θ hinj s i hi]
  ring

@[simp] theorem prefixEpsilon_zero (θ : Fin m → ℝ) : prefixEpsilon θ 0 = 0 := by
  classical
  ext i
  simp [prefixEpsilon,prefixSet,epsilon]

/-- The seed is the telescoping sum of the inserted generators. -/
 theorem sum_flagF (θ : Fin m → ℝ) (r : ℕ) (hr : r ≤ m) :
    ∑ s : Fin m, (if s.val < r then flagF θ s else 0) = prefixEpsilon θ r := by
  induction r with
  | zero => simp only [Nat.not_lt_zero,if_false,Finset.sum_const_zero,prefixEpsilon_zero]
  | succ r ih =>
    have hrm : r < m := by omega
    let t : Fin m := ⟨r,hrm⟩
    have ht : t.val = r := rfl
    have hsum : (∑ s : Fin m, if s.val < r+1 then flagF θ s else 0) =
        (∑ s : Fin m, if s.val < r then flagF θ s else 0) + flagF θ t := by
      calc
        (∑ s : Fin m, if s.val < r+1 then flagF θ s else 0) =
            ∑ s : Fin m, ((if s.val < r then flagF θ s else 0) +
              (if s = t then flagF θ t else 0)) := by
          apply Finset.sum_congr rfl
          intro s hs
          by_cases hsr : s.val < r
          · have hne : s ≠ t := by intro h; have hv := congrArg Fin.val h; rw [ht] at hv; omega
            simp [hsr,show s.val < r+1 by omega,hne]
          · by_cases heq : s = t
            · subst s; simp [ht]
            · have hnot : ¬s.val < r+1 := by intro h; apply heq; apply Fin.ext; rw [ht]; omega
              simp [hsr,hnot,heq]
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    rw [hsum,ih (by omega)]
    change prefixEpsilon θ r + (prefixEpsilon θ (r+1) - prefixEpsilon θ r) = _
    abel

 theorem evenGenerators_mono (θ : Fin m → ℝ) {r s : ℕ} (hrs : r ≤ s) :
    evenGenerators θ r ⊆ evenGenerators θ s := by
  classical
  intro v hv
  rcases Finset.mem_union.mp hv with hf | hg
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ i,lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hrs⟩,rfl⟩
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hg
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ i,⟨lt_of_lt_of_le (Finset.mem_filter.mp hi).2.1 hrs,
        (Finset.mem_filter.mp hi).2.2⟩⟩,rfl⟩

 theorem evenFlagCone_mono (θ : Fin m → ℝ) {r s : ℕ} (hrs : r ≤ s) :
    evenFlagCone θ r ≤ evenFlagCone θ s :=
  Submodule.span_mono (evenGenerators_mono θ hrs)

 theorem oddGenerators_mono (θ : Fin m → ℝ) {r s : ℕ} (hrs : r ≤ s) (N : ℕ) :
    oddGenerators θ r N ⊆ oddGenerators θ s N := by
  classical
  intro v hv
  obtain ⟨k,hk,hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_image.mpr
    ⟨g,evenGenerators_mono θ hrs hg,rfl⟩⟩

 theorem oddFlagCone_mono (θ : Fin m → ℝ) {r s : ℕ} (hrs : r ≤ s) (N : ℕ) :
    oddFlagCone θ r N ≤ oddFlagCone θ s N :=
  Submodule.span_mono (oddGenerators_mono θ hrs N)

 theorem flagF_mem_evenFlagCone (θ : Fin m → ℝ) (r : ℕ) (s : Fin m) (hs : s.val < r) :
    flagF θ s ∈ evenFlagCone θ r := by
  classical
  apply PointedCone.subset_span
  change _ ∈ evenGenerators θ r
  unfold evenGenerators
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ s,hs⟩,rfl⟩

 theorem flagG_mem_evenFlagCone (θ : Fin m → ℝ) (r : ℕ) (s : Fin m)
    (hs : s.val < r) (hw : w (θ s) < 1) : flagG θ s ∈ evenFlagCone θ r := by
  classical
  apply PointedCone.subset_span
  change _ ∈ evenGenerators θ r
  unfold evenGenerators
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ s,⟨hs,hw⟩⟩,rfl⟩

/-- The exact telescoping tail lies in every later flag cone. -/
 theorem prefixEpsilon_sub_mem_evenFlagCone (θ : Fin m → ℝ) (s r : ℕ)
    (hsr : s ≤ r) (hr : r ≤ m) :
    prefixEpsilon θ r - prefixEpsilon θ s ∈ evenFlagCone θ r := by
  induction r with
  | zero =>
    have hs : s = 0 := by omega
    subst s
    simp only [sub_self]
    exact (evenFlagCone θ 0).zero_mem
  | succ r ih =>
    by_cases hs : s = r+1
    · subst s; simp only [sub_self]; exact (evenFlagCone θ (r+1)).zero_mem
    · have hsr' : s ≤ r := by omega
      have hrm : r < m := by omega
      have hold := evenFlagCone_mono θ (Nat.le_succ r) (ih hsr' (by omega))
      have hnew := flagF_mem_evenFlagCone θ (r+1) (⟨r,hrm⟩ : Fin m) (by simp)
      have hadd := (evenFlagCone θ (r+1)).add_mem hold hnew
      convert hadd using 1; dsimp [flagF]; abel

 theorem prefixEpsilon_mem_evenFlagCone (θ : Fin m → ℝ) (r : ℕ) (hr : r ≤ m) :
    prefixEpsilon θ r ∈ evenFlagCone θ r := by
  simpa only [prefixEpsilon_zero,sub_zero] using
    prefixEpsilon_sub_mem_evenFlagCone θ 0 r (Nat.zero_le r) hr

 theorem prefixSet_angles (θ : Fin m → ℝ) (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (r : ℕ) :
    ∀ a ∈ prefixSet θ r, 0 < a ∧ a < Real.pi := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  exact hθ i

 theorem prefixSet_insert (θ : Fin m → ℝ) (s : Fin m) :
    prefixSet θ (s.val+1) = insert (θ s) (prefixSet θ s.val) := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    have hi' := (Finset.mem_filter.mp hi).2
    by_cases his : i.val < s.val
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,his⟩,rfl⟩)
    · have heq : i = s := Fin.ext (by omega)
      simp [heq]
  · intro ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr
        ⟨Finset.mem_univ s,Nat.lt_succ_self _⟩,rfl⟩
    · exact prefixSet_mono θ (Nat.le_succ _) ha

 theorem prefixSet_card (θ : Fin m → ℝ) (hinj : Function.Injective θ) (r : ℕ) (hr : r ≤ m) :
    (prefixSet θ r).card = r := by
  classical
  rw [prefixSet,Finset.card_image_of_injective _ hinj,Fin.card_filter_val_lt,Nat.min_eq_right hr]

/-- Exact source formula `f_s=(w_s/w) eps_s`. -/
 theorem flagF_formula (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (s i : Fin m) :
    flagF θ s i = (w (θ s)/w (θ i)) * prefixEpsilon θ (s.val+1) i := by
  have hs : θ s ∉ prefixSet θ s.val := by rw [prefixSet_mem_iff θ hinj]; omega
  have h := epsilon_add_node hs (hθ s) (prefixSet_angles θ hθ s.val) (θ i)
  rw [← prefixSet_insert θ s] at h
  exact h

 theorem flagG_formula (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (s i : Fin m) :
    flagG θ s i = w (θ s) * ((w (θ i)-1)/w (θ i)) * prefixEpsilon θ (s.val+1) i := by
  change w (θ s) * prefixEpsilon θ (s.val+1) i - flagF θ s i = _
  rw [flagF_formula θ hinj hθ]
  field_simp [(w_pos (hθ i)).ne']

 theorem rho_eq_prod_prefix (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (s : Fin m) (y : ℝ) :
    rho θ s y = ∏ a ∈ prefixSet θ s.val, (1-w a/y) := by
  classical
  rw [prefixSet,Finset.prod_image]
  · rfl
  · intro i hi j hj hij
    exact hinj hij

 theorem sum_epsilon_nodes (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (T : Finset ℝ) (hT : T ⊆ Finset.univ.image θ) (H : ℝ → ℝ) :
    (∑ i : Fin m, epsilon T (θ i) * H (θ i)) = average T H := by
  classical
  calc
    (∑ i : Fin m, epsilon T (θ i) * H (θ i)) =
        ∑ a ∈ Finset.univ.image θ, epsilon T a * H a := by
      rw [Finset.sum_image]
      intro i hi j hj hij
      exact hinj hij
    _ = average T H := by
      symm
      apply Finset.sum_subset hT
      intro a ha hn
      rw [epsilon_of_not_mem hn,zero_mul]

 theorem prefixSet_subset_nodes (θ : Fin m → ℝ) (r : ℕ) :
    prefixSet θ r ⊆ Finset.univ.image θ := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩

/-- The deletion identity and the exact tail-average facet formula,
`lem:structure`(a). -/
 theorem facet_weighted_prefixEpsilon (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (s : Fin m) (r : ℕ) (hsr : s.val ≤ r)
    (H : ℝ → ℝ) :
    facet θ s (fun i => H (θ i) * prefixEpsilon θ r i) =
      average (prefixSet θ r \ prefixSet θ s.val) H := by
  classical
  change (∑ i, rho θ s (w (θ i)) * (H (θ i) * epsilon (prefixSet θ r) (θ i))) = _
  rw [← sum_epsilon_nodes θ hinj _
    (fun a ha => prefixSet_subset_nodes θ r (Finset.mem_sdiff.mp ha).1) H]
  apply Finset.sum_congr rfl
  intro i hi
  rw [epsilon_sdiff _ _ (prefixSet_mono θ hsr) (prefixSet_angles θ hθ r),
    ← rho_eq_prod_prefix θ hinj]
  ring

 theorem rho_before (θ : Fin m → ℝ) (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi)
    (s i : Fin m) (his : i.val < s.val) : rho θ s (w (θ i)) = 0 := by
  unfold rho
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i,his⟩)
    (by rw [div_self (w_pos (hθ i)).ne',sub_self])

 theorem facet_of_supported (θ : Fin m → ℝ) (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi)
    (s : Fin m) {r : ℕ} {v : Vec m} (hv : PrefixSupported r v) (hrs : r ≤ s.val) :
    facet θ s v = 0 := by
  change (∑ i, rho θ s (w (θ i)) * v i) = 0
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hir : i.val < r
  · rw [rho_before θ hθ s i (by omega),zero_mul]
  · rw [hv i (by omega),mul_zero]

 theorem facet_prefixEpsilon (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (s : Fin m) (r : ℕ) :
    facet θ s (prefixEpsilon θ r) = if s.val < r then 1 else 0 := by
  classical
  by_cases hsr : s.val < r
  · rw [if_pos hsr]
    have hne : (prefixSet θ r \ prefixSet θ s.val).Nonempty := by
      refine ⟨θ s,Finset.mem_sdiff.mpr ⟨?_,?_⟩⟩
      · rw [prefixSet_mem_iff θ hinj]; exact hsr
      · rw [prefixSet_mem_iff θ hinj]; omega
    have h := facet_weighted_prefixEpsilon θ hinj hθ s r hsr.le (fun _ => 1)
    simpa only [one_mul, average_one hne
      (fun a ha => prefixSet_angles θ hθ r a (Finset.mem_sdiff.mp ha).1)] using h
  · rw [if_neg hsr]
    exact facet_of_supported θ hθ s (prefixEpsilon_supported θ hinj r) (by omega)

/-- The inserted generators and facets are exactly dual. -/
 theorem facet_flagF (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (s t : Fin m) :
    facet θ s (flagF θ t) = if s = t then 1 else 0 := by
  rw [flagF,map_sub,facet_prefixEpsilon θ hinj hθ,facet_prefixEpsilon θ hinj hθ]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

/-- The simultaneous facet-coordinate map. -/
def facetMap (θ : Fin m → ℝ) : Vec m →ₗ[ℝ] Vec m := LinearMap.pi (facet θ)

/-- Linear combination of the explicit insertion vectors. -/
def flagCombination (θ : Fin m → ℝ) : Vec m →ₗ[ℝ] Vec m :=
  Fintype.linearCombination ℝ (flagF θ)

 theorem facetMap_flagCombination (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (v : Vec m) :
    facetMap θ (flagCombination θ v) = v := by
  ext s
  change facet θ s (∑ i, v i • flagF θ i) = v s
  simp only [map_sum,map_smul,smul_eq_mul,facet_flagF θ hinj hθ,
    mul_ite,mul_one,mul_zero]
  simp

 theorem facetMap_injective (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) : Function.Injective (facetMap θ) := by
  apply LinearMap.injective_iff_surjective.mpr
  intro v
  exact ⟨flagCombination θ v,facetMap_flagCombination θ hinj hθ v⟩

/-- Exact decomposition in the flag basis, `lem:structure`(c). -/
 theorem flag_decomposition (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (v : Vec m) :
    v = ∑ s, facet θ s v • flagF θ s := by
  apply facetMap_injective θ hinj hθ
  exact (facetMap_flagCombination θ hinj hθ (facetMap θ v)).symm

/-- The coordinate isomorphism whose inverse is the explicit flag basis. -/
def flagCoordinates (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) : Vec m ≃ₗ[ℝ] Vec m :=
  LinearEquiv.ofBijective (facetMap θ) ⟨facetMap_injective θ hinj hθ,
    fun v => ⟨flagCombination θ v,facetMap_flagCombination θ hinj hθ v⟩⟩

/-- The insertion vectors as an actual basis, with the manuscript facets
as its coordinate functionals. -/
def flagBasis (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) : Module.Basis (Fin m) ℝ (Vec m) :=
  Module.Basis.ofEquivFun (flagCoordinates θ hinj hθ)

 theorem flagBasis_repr (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (v : Vec m) (s : Fin m) :
    (flagBasis θ hinj hθ).repr v s = facet θ s v := by
  rw [flagBasis,Module.Basis.ofEquivFun_repr_apply]
  rfl

 theorem flagBasis_apply (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (s : Fin m) :
    flagBasis θ hinj hθ s = flagF θ s := by
  classical
  apply facetMap_injective θ hinj hθ
  ext t
  change facet θ t (flagBasis θ hinj hθ s) = facet θ t (flagF θ s)
  rw [← flagBasis_repr θ hinj hθ,Module.Basis.repr_self,facet_flagF θ hinj hθ]
  simp only [Finsupp.single_apply,eq_comm]

/-- The cone of the insertion vectors alone, before adjoining compensation
vectors. -/
def flagSpineCone (θ : Fin m → ℝ) (r : ℕ) : PointedCone ℝ (Vec m) :=
  PointedCone.span ℝ {v | ∃ s : Fin m, s.val < r ∧ flagF θ s = v}

 theorem flagSpineCone_le (θ : Fin m → ℝ) (r : ℕ) :
    flagSpineCone θ r ≤ evenFlagCone θ r := by
  classical
  apply Submodule.span_le.mpr
  rintro v ⟨s,hs,rfl⟩
  apply PointedCone.subset_span
  change _ ∈ evenGenerators θ r
  unfold evenGenerators
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ s,hs⟩,rfl⟩

 theorem flagSpineCone_facet_nonneg (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (r : ℕ) (s : Fin m)
    {v : Vec m} (hv : v ∈ flagSpineCone θ r) : 0 ≤ facet θ s v := by
  let H : PointedCone ℝ (Vec m) := (PointedCone.positive ℝ ℝ).comap (facet θ s)
  have hle : flagSpineCone θ r ≤ H := by
    apply Submodule.span_le.mpr
    rintro v ⟨t,ht,rfl⟩
    change 0 ≤ facet θ s (flagF θ t)
    rw [facet_flagF θ hinj hθ]
    split_ifs <;> norm_num
  exact hle hv

 theorem mem_flagSpineCone_iff (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (r : ℕ)
    {v : Vec m} (hv : PrefixSupported r v) :
    v ∈ flagSpineCone θ r ↔ ∀ s : Fin m, s.val < r → 0 ≤ facet θ s v := by
  constructor
  · intro h s hs
    exact flagSpineCone_facet_nonneg θ hinj hθ r s h
  · intro h
    rw [flag_decomposition θ hinj hθ v]
    apply (flagSpineCone θ r).sum_mem
    intro s hs
    by_cases hsr : s.val < r
    · apply PointedCone.smul_mem _ (h s hsr)
      exact PointedCone.subset_span ⟨s,hsr,rfl⟩
    · rw [facet_of_supported θ hθ s hv (by omega),zero_smul]
      exact (flagSpineCone θ r).zero_mem

 theorem facet_flagG (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (s t : Fin m) :
    facet θ s (flagG θ t) =
      if s.val < t.val then w (θ t) else if s = t then w (θ t)-1 else 0 := by
  rw [flagG,map_sub,map_smul,smul_eq_mul,facet_prefixEpsilon θ hinj hθ,facet_flagF θ hinj hθ]
  split_ifs <;> simp_all only [Fin.ext_iff] <;> first | omega | ring

/-- The compensation step, with the actual flag generators and facets.
All support, sign and coefficient conditions are explicit. -/
 theorem compensation (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (t : Fin m)
    (_hw0 : 0 < w (θ t)) (hw1 : w (θ t) < 1) {v : Vec m}
    (hv : PrefixSupported (t.val+1) v)
    (hcomp : ∀ s : Fin m, s.val < t.val →
      0 ≤ (1-w (θ t))*facet θ s v + w (θ t)*min (facet θ t v) 0) :
    v ∈ evenFlagCone θ (t.val+1) := by
  classical
  have hden : 0 < 1-w (θ t) := by linarith
  by_cases hlast : 0 ≤ facet θ t v
  · apply flagSpineCone_le θ (t.val+1)
    apply (mem_flagSpineCone_iff θ hinj hθ _ hv).mpr
    intro s hs
    by_cases heq : s = t
    · simpa only [heq] using hlast
    · have hst : s.val < t.val := by have hne : s.val ≠ t.val := fun h => heq (Fin.ext h); omega
      have h := hcomp s hst
      rw [min_eq_right hlast] at h
      nlinarith
  · let nu : ℝ := -facet θ t v / (1-w (θ t))
    have hnu : 0 ≤ nu := div_nonneg (by linarith) hden.le
    have hg : flagG θ t ∈ evenFlagCone θ (t.val+1) := by
      exact flagG_mem_evenFlagCone θ (t.val+1) t (by omega) hw1
    have hsupport : PrefixSupported (t.val+1) (v-nu • flagG θ t) := by
      intro i hi
      change v i - nu * flagG θ t i = 0
      rw [hv i hi,flagG_supported θ hinj t i hi]
      ring
    have hres : v-nu • flagG θ t ∈ flagSpineCone θ (t.val+1) := by
      apply (mem_flagSpineCone_iff θ hinj hθ _ hsupport).mpr
      intro s hs
      rw [map_sub,map_smul,smul_eq_mul,facet_flagG θ hinj hθ]
      by_cases heq : s = t
      · subst s
        simp only [lt_self_iff_false,if_false]
        dsimp [nu]
        have heq : facet θ t v - (-facet θ t v/(1-w (θ t)))*(w (θ t)-1) = 0 := by
          field_simp [hden.ne']; ring
        rw [heq]
      · have hst : s.val < t.val := by have hne : s.val ≠ t.val := fun h => heq (Fin.ext h); omega
        rw [if_pos hst]
        have h := hcomp s hst
        rw [min_eq_left (le_of_not_ge hlast)] at h
        dsimp [nu]
        apply nonneg_of_mul_nonneg_right _ hden
        have heq : (facet θ s v - (-facet θ t v/(1-w (θ t)))*w (θ t)) * (1-w (θ t)) =
            (1-w (θ t))*facet θ s v + w (θ t)*facet θ t v := by
          field_simp [hden.ne']; ring
        nlinarith [heq]
    have hsum := (evenFlagCone θ (t.val+1)).add_mem
      (PointedCone.smul_mem _ hnu hg) (flagSpineCone_le θ (t.val+1) hres)
    have heq : nu • flagG θ t + (v-nu • flagG θ t) = v := by abel
    rwa [heq] at hsum

/-- The two cross-return maps in the seven-condition reduction. -/
def ueMap (θ : Fin m → ℝ) (eps : Vec m) (a j : ℕ) : Vec m →ₗ[ℝ] Vec m :=
  rankOneMap eps (fun i => -U (a : ℤ) (θ i)) (fun i => D (j : ℤ) (θ i))

def eeMap (θ : Fin m → ℝ) (eps : Vec m) (k j : ℕ) : Vec m →ₗ[ℝ] Vec m :=
  rankOneMap eps (fun i => -D (j : ℤ) (θ i)) (fun i => w (θ i) * U (k : ℤ) (θ i))

/-- The seven exact conditions of `lem:decoupling`. The first condition has
both its displayed observation clauses. These hypotheses contain only
one-factor signs and the specified diagonal/rank-one maps. -/
structure DecoupledData (θ : Fin m → ℝ) (eps : Vec m) (N : ℕ)
    (Cu Ce : PointedCone ℝ (Vec m)) : Prop where
  U_sign : ∀ k : ℕ, 1 ≤ k → k < N → ∀ x ∈ Cu,
    0 ≤ dotForm (fun i => U (k : ℤ) (θ i)) x
  total_sign : ∀ x ∈ Cu, 0 ≤ total x
  D_sign : ∀ k : ℕ, k < N → ∀ y ∈ Ce,
    0 ≤ dotForm (fun i => D (k : ℤ) (θ i)) y
  seed : eps ∈ Ce
  D_diagonal : ∀ j : ℕ, j < N → ∀ x ∈ Cu,
    diagonal (fun i => D (j : ℤ) (θ i)) x ∈ Cu
  wU_diagonal : ∀ k : ℕ, 1 ≤ k → k < N → ∀ y ∈ Ce,
    diagonal (fun i => w (θ i) * U (k : ℤ) (θ i)) y ∈ Cu
  ue_return : ∀ j : ℕ, j < N → ∀ a : ℕ, a = j ∨ a = j+1 →
    ∀ x ∈ Cu, ueMap θ eps a j x ∈ Ce
  ee_return : ∀ k : ℕ, 1 ≤ k → k < N → ∀ j : ℕ, j = k-1 ∨ j = k →
    ∀ y ∈ Ce, eeMap θ eps k j y ∈ Ce

/-- The rank-one computation behind all four return blocks in the source.
It is valid before any trigonometric or cone inequalities are used. -/
 theorem negative_U_block (a eps H A I G x y : Vec m) (heps : total eps = 1) :
    -((spectralSystem a eps heps).U
      (-(diagonal H x + diagonal G y), diagonal A x + diagonal I y)) =
      (diagonal H x + diagonal G y,
        rankOneMap eps (-A) H x + rankOneMap eps (-I) G y) := by
  rw [spectralSystem_U]
  have htotal : total (-(diagonal H x + diagonal G y)) = -dotForm H x - dotForm G y := by
    simp only [map_neg,map_add,total_apply,dotForm_apply,diagonal_apply]
    ring
  rw [htotal]
  ext i <;> simp only [Prod.fst_neg,Prod.snd_neg,
    rankOneMap_apply,Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,diagonal_apply]
  · ring
  · ring

/-- Continuous linear inclusions of cones extend to their literal closures. -/
 theorem linear_mem_closure (L : Vec m →ₗ[ℝ] Vec m) (C B : PointedCone ℝ (Vec m))
    (hL : ∀ v ∈ C, L v ∈ B) {v : Vec m} (hv : v ∈ C.closure) : L v ∈ B.closure := by
  have hclosed : IsClosed (L ⁻¹' (B.closure : Set (Vec m))) :=
    isClosed_closure.preimage L.continuous_of_finiteDimensional
  exact closure_minimal (s := (C : Set (Vec m)))
    (t := L ⁻¹' (B.closure : Set (Vec m))) (fun x hx => subset_closure (hL x hx)) hclosed hv

 theorem form_nonneg_closure (L : Module.Dual ℝ (Vec m)) (C : PointedCone ℝ (Vec m))
    (hL : ∀ v ∈ C, 0 ≤ L v) {v : Vec m} (hv : v ∈ C.closure) : 0 ≤ L v := by
  have hclosed : IsClosed {v : Vec m | 0 ≤ L v} :=
    isClosed_le continuous_const L.continuous_of_finiteDimensional
  exact closure_minimal hL hclosed hv

/-- Each of the seven conditions survives closing the two explicitly
generated cones. Closedness is proved by construction, not postulated for
an arbitrary linear image. -/
def DecoupledData.closure {θ : Fin m → ℝ} {eps : Vec m} {N : ℕ}
    {Cu Ce : PointedCone ℝ (Vec m)} (K : DecoupledData θ eps N Cu Ce) :
    DecoupledData θ eps N Cu.closure Ce.closure where
  U_sign k hk hkn _v hv := form_nonneg_closure _ Cu (K.U_sign k hk hkn) hv
  total_sign _v hv := form_nonneg_closure _ Cu K.total_sign hv
  D_sign k hkn _v hv := form_nonneg_closure _ Ce (K.D_sign k hkn) hv
  seed := subset_closure K.seed
  D_diagonal j hj _v hv := linear_mem_closure _ Cu Cu (K.D_diagonal j hj) hv
  wU_diagonal k hk hkn _v hv := linear_mem_closure _ Ce Cu (K.wU_diagonal k hk hkn) hv
  ue_return j hj a ha _v hv := linear_mem_closure _ Cu Ce (K.ue_return j hj a ha) hv
  ee_return k hk hkn j hj _v hv := linear_mem_closure _ Ce Ce (K.ee_return k hk hkn j hj) hv

 theorem negU_X_zpow (θ : Fin m → ℝ) (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi)
    (eps : Vec m) (heps : total eps = 1) (v : Coordinates m) (k : ℤ) :
    -((spectralSystem (weights θ) eps heps).U
      (((spectralSystem (weights θ) eps heps).X ^ k) v)) =
      (diagonal (dVector θ (k-1)) v.1 + diagonal (weights θ*uVector θ k) v.2,
        rankOneMap eps (-uVector θ k) (dVector θ (k-1)) v.1 +
          rankOneMap eps (-dVector θ k) (weights θ*uVector θ k) v.2) := by
  change -((spectralSystem (weights θ) eps heps).U ((spectralX (weights θ) ^ k) v)) = _
  rw [spectralX_zpow θ hθ]
  have heq : shiftFormula θ k v =
      (-(diagonal (dVector θ (k-1)) v.1 + diagonal (weights θ*uVector θ k) v.2),
        diagonal (uVector θ k) v.1 + diagonal (dVector θ k) v.2) := by
    ext i <;> simp only [shiftFormula,Pi.neg_apply,Pi.sub_apply,Pi.add_apply]; ring
  rw [heq,negative_U_block]

 theorem negU_X_E_zpow (θ : Fin m → ℝ) (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi)
    (eps : Vec m) (heps : total eps = 1) (v : Coordinates m) (k : ℤ) :
    -((spectralSystem (weights θ) eps heps).U
      (((spectralSystem (weights θ) eps heps).X ^ k) ((spectralSystem (weights θ) eps heps).E v))) =
      (diagonal (dVector θ k) v.1 + diagonal (weights θ*uVector θ k) v.2,
        rankOneMap eps (-uVector θ (k+1)) (dVector θ k) v.1 +
          rankOneMap eps (-dVector θ k) (weights θ*uVector θ k) v.2) := by
  change -((spectralSystem (weights θ) eps heps).U
    ((spectralX (weights θ) ^ k) (spectralE v))) = _
  rw [spectralX_zpow θ hθ,shiftFormula_E θ hθ,negative_U_block]

/-- The two literal coordinate cones, before passing to phases. -/
def coordinateCone (Cu Ce : PointedCone ℝ (Vec m)) : PointedCone ℝ (Coordinates m) :=
  Cu.prod Ce

 theorem equiv_linearMap_pow {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V ≃ₗ[ℝ] V) (k : ℕ) (v : V) : (L.toLinearMap ^ k) v = (L ^ k) v := by
  rw [Module.End.pow_apply,LinearEquiv.pow_apply]
  rfl

 theorem spectral_pow (θ : Fin m → ℝ) (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi)
    (eps : Vec m) (heps : total eps = 1) (v : Coordinates m) (k : ℕ) :
    ((spectralSystem (weights θ) eps heps).X.toLinearMap ^ k) v = shiftFormula θ k v := by
  rw [equiv_linearMap_pow]
  simpa only [zpow_natCast] using spectralX_zpow θ hθ (k : ℤ) v

 theorem DecoupledData.negU_X_mem {θ : Fin m → ℝ} {eps : Vec m} {N : ℕ}
    {Cu Ce : PointedCone ℝ (Vec m)} (K : DecoupledData θ eps N Cu Ce)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (heps : total eps = 1)
    (k : ℕ) (hk : 0 < k) (hkn : k < N) {v : Coordinates m}
    (hv : v ∈ coordinateCone Cu Ce) :
    -((spectralSystem (weights θ) eps heps).U
      (((spectralSystem (weights θ) eps heps).X.toLinearMap ^ k) v)) ∈ coordinateCone Cu Ce := by
  have hcast : ((k-1 : ℕ) : ℤ) = (k : ℤ)-1 := by omega
  have hpow : ((spectralSystem (weights θ) eps heps).X.toLinearMap ^ k) v =
      (((spectralSystem (weights θ) eps heps).X ^ (k : ℤ)) v) := by
    rw [equiv_linearMap_pow,zpow_natCast]
  rw [hpow,negU_X_zpow θ hθ]
  constructor
  · exact Cu.add_mem (by simpa only [dVector,hcast] using K.D_diagonal (k-1) (by omega) v.1 hv.1)
      (K.wU_diagonal k hk hkn v.2 hv.2)
  · exact Ce.add_mem (by simpa only [ueMap,uVector,dVector,Pi.neg_apply,hcast] using (K.ue_return (k-1) (by omega) k (Or.inr (by omega)) v.1 hv.1))
      (by simpa only [eeMap,dVector,uVector,weights,Pi.mul_apply,Pi.neg_apply] using (K.ee_return k hk hkn k (Or.inr rfl) v.2 hv.2))

 theorem DecoupledData.negU_X_E_mem {θ : Fin m → ℝ} {eps : Vec m} {N : ℕ}
    {Cu Ce : PointedCone ℝ (Vec m)} (K : DecoupledData θ eps N Cu Ce)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (heps : total eps = 1)
    (k : ℕ) (hk : 0 < k) (hkn : k < N) {v : Coordinates m}
    (hv : v ∈ coordinateCone Cu Ce) :
    -((spectralSystem (weights θ) eps heps).U
      (((spectralSystem (weights θ) eps heps).X.toLinearMap ^ k)
        ((spectralSystem (weights θ) eps heps).E v))) ∈ coordinateCone Cu Ce := by
  have hpow : ∀ z, ((spectralSystem (weights θ) eps heps).X.toLinearMap ^ k) z =
      (((spectralSystem (weights θ) eps heps).X ^ (k : ℤ)) z) := by
    intro z; rw [equiv_linearMap_pow,zpow_natCast]
  rw [hpow,negU_X_E_zpow θ hθ]
  constructor
  · exact Cu.add_mem (K.D_diagonal k hkn v.1 hv.1) (K.wU_diagonal k hk hkn v.2 hv.2)
  · exact Ce.add_mem (by simpa only [ueMap,uVector,dVector,Pi.neg_apply,Nat.cast_add,Nat.cast_one] using (K.ue_return k hkn (k+1) (Or.inr rfl) v.1 hv.1))
      (by simpa only [eeMap,dVector,uVector,weights,Pi.mul_apply,Pi.neg_apply] using (K.ee_return k hk hkn k (Or.inr rfl) v.2 hv.2))

 theorem spectral_h_shift_E (θ : Fin m → ℝ) (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi)
    (eps : Vec m) (heps : total eps = 1) (v : Coordinates m) (k : ℤ) :
    (spectralSystem (weights θ) eps heps).h
      (((spectralSystem (weights θ) eps heps).X ^ k) ((spectralSystem (weights θ) eps heps).E v)) =
      dotForm (uVector θ k) v.1 + dotForm (dVector θ (k-1)) v.2 := by
  rw [spectral_h_shift θ hθ]
  change dotForm (uVector θ (k-1)) (-v.1) + dotForm (dVector θ (k-1)) (v.1+v.2) = _
  rw [map_neg,map_add]
  have h : dotForm (dVector θ (k-1)) v.1 =
      dotForm (uVector θ (k-1)) v.1 + dotForm (uVector θ k) v.1 := by
    simp only [dotForm_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi := D_eq_U_add_U_succ (k-1) (hθ i)
    rw [sub_add_cancel] at hi
    dsimp [dVector,uVector]
    rw [hi]; ring
  linarith

 theorem DecoupledData.U_sign_endpoints {θ : Fin m → ℝ} {eps : Vec m} {N : ℕ}
    {Cu Ce : PointedCone ℝ (Vec m)} (K : DecoupledData θ eps N Cu Ce)
    (hUN : ∀ i, U (N : ℤ) (θ i) = 0) (k : ℕ) (hk : k ≤ N) {x : Vec m} (hx : x ∈ Cu) :
    0 ≤ dotForm (uVector θ k) x := by
  by_cases hz : k = 0
  · subst k; simp [uVector,dotForm,U_zero]
  · by_cases heq : k = N
    · subst k; simp [uVector,dotForm,hUN]
    · exact K.U_sign k (by omega) (by omega) x hx

/-- The seven inequalities give the full even finite cone design.
The only additional algebraic data are its antiperiod and a cyclic seed,
which are supplied by recognition of the canonical floor. -/
def DecoupledData.evenPhased {θ : Fin m → ℝ} {eps : Vec m} {N : ℕ}
    {Cu Ce : PointedCone ℝ (Vec m)} (K : DecoupledData θ eps N Cu Ce)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (heps : total eps = 1)
    (hN : 2 ≤ N) (hUN : ∀ i, U (N : ℤ) (θ i) = 0)
    (hCu : IsClosed (Cu : Set (Vec m))) (hCe : IsClosed (Ce : Set (Vec m)))
    (hanti : (spectralSystem (weights θ) eps heps).X.toLinearMap ^ N = -LinearMap.id)
    (hleast : ∀ k, 0 < k → (spectralSystem (weights θ) eps heps).X.toLinearMap ^ k =
      -LinearMap.id → N ≤ k)
    (hcyclic : Submodule.span ℝ (Set.range (fun n : ℕ =>
      ((spectralSystem (weights θ) eps heps).A.toLinearMap ^ n)
        (spectralSystem (weights θ) eps heps).e)) = ⊤) :
    ConeSystems.EvenFiniteOrder (spectralSystem (weights θ) eps heps).X.toLinearMap
      (spectralSystem (weights θ) eps heps).U.toLinearMap
      (spectralSystem (weights θ) eps heps).E.toLinearMap
      (spectralSystem (weights θ) eps heps).e
      (spectralSystem (weights θ) eps heps).c (spectralSystem (weights θ) eps heps).h
      (spectralSystem (weights θ) eps heps).φ N where
  antiperiod_pos := by omega
  antiperiod := hanti
  least_antiperiod := hleast
  C := coordinateCone Cu Ce
  closed_C := hCu.prod hCe
  interior_C := Separation.interior_nonempty_of_cyclic _
    (spectralSystem (weights θ) eps heps).A.toLinearMap _ ⟨Cu.zero_mem,K.seed⟩
    (fun v hv => by
      change -((spectralSystem (weights θ) eps heps).U
        ((spectralSystem (weights θ) eps heps).X v)) ∈ coordinateCone Cu Ce
      simpa only [pow_one] using (K.negU_X_mem hθ heps 1 (by omega) (by omega) hv)) hcyclic
  seed := ⟨Cu.zero_mem,K.seed⟩
  c_C v hv := by
    rw [spectralSystem_c]
    have hd : (fun i : Fin m => D (0 : ℤ) (θ i)) = fun _ => (1 : ℝ) := by
      funext i
      exact D_zero (hθ i)
    have hs := K.D_sign 0 (by omega) v.2 hv.2
    change 0 ≤ dotForm (fun i => D (0 : ℤ) (θ i)) v.2 at hs
    rw [hd] at hs
    exact hs
  phi_C v hv := by rw [spectralSystem_phi]; exact K.total_sign v.1 hv.1
  c_Y k hk hkn v hv := by
    rcases hv with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
    · change 0 ≤ (spectralSystem (weights θ) eps heps).c
        (((spectralSystem (weights θ) eps heps).X.toLinearMap ^ k) z)
      rw [spectral_pow θ hθ]
      change 0 ≤ total (diagonal (uVector θ k) z.1 + diagonal (dVector θ k) z.2)
      rw [map_add,total_diagonal,total_diagonal]
      exact add_nonneg (K.U_sign k hk hkn z.1 hz.1) (K.D_sign k hkn z.2 hz.2)
    · change 0 ≤ (spectralSystem (weights θ) eps heps).c
        (((spectralSystem (weights θ) eps heps).X.toLinearMap ^ k)
          ((spectralSystem (weights θ) eps heps).E z))
      rw [spectral_pow θ hθ]
      change 0 ≤ total ((shiftFormula θ (k : ℤ) (spectralE z)).2)
      rw [shiftFormula_E θ hθ,map_add,total_diagonal,total_diagonal]
      exact add_nonneg (by simpa only [Nat.cast_add,Nat.cast_one] using (K.U_sign_endpoints hUN (k+1) (by omega) hz.1)) (K.D_sign k hkn z.2 hz.2)
  h_Y k hk hkn v hv := by
    have hcast : ((k-1 : ℕ) : ℤ) = (k : ℤ)-1 := by omega
    rcases hv with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
    · change 0 ≤ (spectralSystem (weights θ) eps heps).h
        (((spectralSystem (weights θ) eps heps).X.toLinearMap ^ k) z)
      have hp : ((spectralSystem (weights θ) eps heps).X.toLinearMap ^ k) z =
          (((spectralSystem (weights θ) eps heps).X ^ (k : ℤ)) z) := by
        rw [equiv_linearMap_pow,zpow_natCast]
      rw [hp,spectral_h_shift θ hθ]
      exact add_nonneg (by simpa only [hcast] using (K.U_sign_endpoints hUN (k-1) (by omega) hz.1))
        (by simpa only [dVector,hcast] using K.D_sign (k-1) (by omega) z.2 hz.2)
    · change 0 ≤ (spectralSystem (weights θ) eps heps).h
        (((spectralSystem (weights θ) eps heps).X.toLinearMap ^ k)
          ((spectralSystem (weights θ) eps heps).E z))
      have hp : ∀ z, ((spectralSystem (weights θ) eps heps).X.toLinearMap ^ k) z =
          (((spectralSystem (weights θ) eps heps).X ^ (k : ℤ)) z) := by
        intro z; rw [equiv_linearMap_pow,zpow_natCast]
      rw [hp,spectral_h_shift_E θ hθ]
      exact add_nonneg (K.U_sign k hk hkn z.1 hz.1)
        (by simpa only [dVector,hcast] using K.D_sign (k-1) (by omega) z.2 hz.2)
  U_C v hv := by
    change (spectralSystem (weights θ) eps heps).U v ∈ coordinateCone Cu Ce
    rw [spectralSystem_U]
    exact ⟨hv.1,Ce.add_mem hv.2 (PointedCone.smul_mem Ce (K.total_sign v.1 hv.1) K.seed)⟩
  negU_Y k hk hkn v hv := by
    rcases hv with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
    · exact K.negU_X_mem hθ heps k hk hkn hz
    · exact K.negU_X_E_mem hθ heps k hk hkn hz

/-- The explicit spectral weights have the required seed normalization. -/
 theorem prefixEpsilon_total (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (r : ℕ) (hr : 0 < r) (hrm : r ≤ m) :
    total (prefixEpsilon θ r) = 1 := by
  have hm : 0 < m := by omega
  have hne : (prefixSet θ r).Nonempty := ⟨θ ⟨0,hm⟩,
    (prefixSet_mem_iff θ hinj r ⟨0,hm⟩).mpr hr⟩
  have h := sum_epsilon_nodes θ hinj (prefixSet θ r) (prefixSet_subset_nodes θ r) (fun _ => 1)
  simpa only [mul_one,total_apply,prefixEpsilon,average_one hne (prefixSet_angles θ hθ r)] using h

/-- Dimension of the constructed odd/even coordinate space. -/
 theorem finrank_coordinates (m : ℕ) : Module.finrank ℝ (Coordinates m) = 2*m := by
  simp [Coordinates,Vec,Module.finrank_prod]; omega

/-- The actual spectral response has coefficients equal to the explicit
weighted `D_n` average. This is the input for the partial-fraction dictionary. -/
 theorem spectral_response_coeff (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (r : ℕ) (hr : 0 < r) (hrm : r ≤ m) (n : ℕ) :
    PowerSeries.coeff n (spectralSystem (weights θ) (prefixEpsilon θ r)
      (prefixEpsilon_total θ hinj hθ r hr hrm)).response =
      average (prefixSet θ r) (D (n : ℤ)) := by
  rw [RankOneSystem.coeff_response]
  change (spectralSystem (weights θ) (prefixEpsilon θ r)
    (prefixEpsilon_total θ hinj hθ r hr hrm)).c
      (((spectralSystem (weights θ) (prefixEpsilon θ r)
        (prefixEpsilon_total θ hinj hθ r hr hrm)).X ^ n) (0,prefixEpsilon θ r)) = _
  rw [← zpow_natCast,spectral_observation θ hθ]
  simp only [coordinateSequence,dotForm_apply,Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_add,dVector]
  simpa only [mul_comm] using sum_epsilon_nodes θ hinj (prefixSet θ r)
    (prefixSet_subset_nodes θ r) (D (n : ℤ))

/-- The exact rank-one facet identity, `lem:structure`(d). -/
 theorem spectral_response_mul_deltaSet (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (r : ℕ) (hr : 0 < r) (hrm : r ≤ m) :
    (spectralSystem (weights θ) (prefixEpsilon θ r)
      (prefixEpsilon_total θ hinj hθ r hr hrm)).response *
        ((deltaSet (prefixSet θ r) : Polynomial ℝ) : PowerSeries ℝ) =
      (1+PowerSeries.X)^(2*r-1) := by
  have hm : 0 < m := by omega
  have hne : (prefixSet θ r).Nonempty := ⟨θ ⟨0,hm⟩,
    (prefixSet_mem_iff θ hinj r ⟨0,hm⟩).mpr hr⟩
  have hseries : (spectralSystem (weights θ) (prefixEpsilon θ r)
      (prefixEpsilon_total θ hinj hθ r hr hrm)).response =
      PowerSeries.mk (fun n : ℕ => average (prefixSet θ r) (D (n : ℤ))) := by
    ext n
    rw [spectral_response_coeff θ hinj hθ r hr hrm]
    simp only [PowerSeries.coeff_mk]
  rw [hseries]
  simpa only [prefixSet_card θ hinj r hrm] using
    average_D_series_mul_deltaSet hne (prefixSet_angles θ hθ r)

/-- The exact rank-one facet identity, `lem:structure`(d). -/
 theorem facet_rankOneMap_prefixEpsilon (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (s : Fin m) (r : ℕ) (hsr : s.val < r)
    (H G K : ℝ → ℝ) :
    facet θ s (rankOneMap (prefixEpsilon θ r) (fun i => H (θ i)) (fun i => G (θ i))
      (fun i => K (θ i) * prefixEpsilon θ r i)) =
      average (prefixSet θ r \ prefixSet θ s.val) (fun a => H a*K a) +
        average (prefixSet θ r) (fun a => G a*K a) := by
  rw [rankOneMap_apply,map_add,map_smul,smul_eq_mul,facet_prefixEpsilon θ hinj hθ,if_pos hsr,mul_one]
  have hd : diagonal (fun i => H (θ i)) (fun i => K (θ i)*prefixEpsilon θ r i) =
      fun i => (H (θ i)*K (θ i))*prefixEpsilon θ r i := by ext i; simp only [diagonal_apply]; ring
  rw [hd,facet_weighted_prefixEpsilon θ hinj hθ s r hsr.le (fun a => H a*K a)]
  congr 1
  convert sum_epsilon_nodes θ hinj (prefixSet θ r) (prefixSet_subset_nodes θ r)
    (fun a => G a*K a) using 1
  simp only [dotForm_apply,prefixEpsilon]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Generatorwise nonnegativity extends to the actual conic span. -/
 theorem dotForm_prefixEpsilon (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (r : ℕ) (H : ℝ → ℝ) :
    dotForm (fun i => H (θ i)) (prefixEpsilon θ r) = average (prefixSet θ r) H := by
  simpa only [dotForm_apply,prefixEpsilon,mul_comm] using
    sum_epsilon_nodes θ hinj (prefixSet θ r) (prefixSet_subset_nodes θ r) H

 theorem dotForm_flagF (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (s : Fin m) (H : ℝ → ℝ) :
    dotForm (fun i => H (θ i)) (flagF θ s) =
      w (θ s) * average (prefixSet θ (s.val+1)) (fun a => H a/w a) := by
  rw [← dotForm_prefixEpsilon θ hinj]
  simp only [dotForm_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [flagF_formula θ hinj hθ]
  ring

 theorem dotForm_flagG (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (s : Fin m) (H : ℝ → ℝ) :
    dotForm (fun i => H (θ i)) (flagG θ s) =
      w (θ s) * average (prefixSet θ (s.val+1)) (fun a => H a*(w a-1)/w a) := by
  rw [← dotForm_prefixEpsilon θ hinj]
  simp only [dotForm_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [flagG_formula θ hinj hθ]
  ring

/-- The rank-one facet formula also allows an earlier inserted input in a
later ambient floor. This is the form used by the flag compensation estimates. -/
 theorem facet_rankOneMap_weighted_prefixEpsilon (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (s : Fin m) (t r : ℕ)
    (hst : s.val ≤ t) (hsr : s.val < r) (H G K : ℝ → ℝ) :
    facet θ s (rankOneMap (prefixEpsilon θ r) (fun i => H (θ i)) (fun i => G (θ i))
      (fun i => K (θ i) * prefixEpsilon θ t i)) =
      average (prefixSet θ t \ prefixSet θ s.val) (fun a => H a*K a) +
        average (prefixSet θ t) (fun a => G a*K a) := by
  rw [rankOneMap_apply,map_add,map_smul,smul_eq_mul,facet_prefixEpsilon θ hinj hθ,if_pos hsr,mul_one]
  have hd : diagonal (fun i => H (θ i)) (fun i => K (θ i)*prefixEpsilon θ t i) =
      fun i => (H (θ i)*K (θ i))*prefixEpsilon θ t i := by ext i; simp only [diagonal_apply]; ring
  rw [hd,facet_weighted_prefixEpsilon θ hinj hθ s t hst (fun a => H a*K a)]
  congr 1
  convert sum_epsilon_nodes θ hinj (prefixSet θ t) (prefixSet_subset_nodes θ t)
    (fun a => G a*K a) using 1
  simp only [dotForm_apply,prefixEpsilon]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Generatorwise nonnegativity extends to the actual conic span. -/
 theorem form_nonneg_span (A : Set (Vec m)) (L : Module.Dual ℝ (Vec m))
    (hL : ∀ v ∈ A, 0 ≤ L v) {v : Vec m} (hv : v ∈ PointedCone.span ℝ A) : 0 ≤ L v := by
  let B : PointedCone ℝ (Vec m) := (PointedCone.positive ℝ ℝ).comap L
  have hle : PointedCone.span ℝ A ≤ B := Submodule.span_le.mpr hL
  exact hle hv

/-- Generatorwise linear inclusion extends to the actual conic span. -/
 theorem linear_mem_span (A : Set (Vec m)) (B : PointedCone ℝ (Vec m))
    (L : Vec m →ₗ[ℝ] Vec m) (hL : ∀ v ∈ A, L v ∈ B)
    {v : Vec m} (hv : v ∈ PointedCone.span ℝ A) : L v ∈ B := by
  have hle : PointedCone.span ℝ A ≤ B.comap L := Submodule.span_le.mpr hL
  exact hle hv

/-- Condition (v) is built into the definition of the odd generators. -/
 theorem wU_mem_oddFlagCone (θ : Fin m → ℝ) (r N k : ℕ) (hk : 1 ≤ k) (hkn : k < N)
    {v : Vec m} (hv : v ∈ evenFlagCone θ r) :
    diagonal (fun i => w (θ i)*U (k : ℤ) (θ i)) v ∈ oddFlagCone θ r N := by
  classical
  refine linear_mem_span (evenGenerators θ r) (oddFlagCone θ r N)
    (diagonal (fun i => w (θ i)*U (k : ℤ) (θ i))) ?_ hv
  intro x hx
  apply PointedCone.subset_span
  change _ ∈ oddGenerators θ r N
  unfold oddGenerators
  exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_Icc.mpr ⟨hk,by omega⟩,
    Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩

section Recognition

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (θ : Fin m → ℝ) (eps : Vec m) (heps : total eps = 1)
    (T : RankOneSystem W) (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : 1 = T.ν) (hresponse : (spectralSystem (weights θ) eps heps).response = T.response)
    (hdim : 2*m = Module.finrank ℝ W)

/-- Exact coordinates in any canonical minimal floor with the same response.
The isomorphism is constructed from observation, rather than assumed. -/
def spectralEquiv : Coordinates m ≃ₗ[ℝ] W :=
  Realization.equivOfFinrankEq (spectralSystem (weights θ) eps heps) T hreach hobs hν hresponse
    ((finrank_coordinates m).trans hdim)

/-- The spectral dictionary preserves all primitive rank-one data. -/
def spectralHom : ObservationCones.SystemHom (spectralSystem (weights θ) eps heps) T where
  toLinearMap := (spectralEquiv θ eps heps T hreach hobs hν hresponse hdim).toLinearMap
  map_X := Realization.equivOfFinrankEq_X _ _ _ _ _ _ _
  map_E := Realization.equivOfFinrankEq_E _ _ _ _ _ _ _
  map_e := Realization.equivOfFinrankEq_e _ _ _ _ _ _ _
  pull_c := Realization.equivOfFinrankEq_c _ _ _ _ _ _ _

 theorem spectralEquiv_observation (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi)
    (v : Coordinates m) (n : ℤ) :
    T.observation (spectralEquiv θ eps heps T hreach hobs hν hresponse hdim v) n =
      coordinateSequence θ v n := by
  rw [spectralEquiv,Realization.equivOfFinrankEq_observation]
  exact spectral_observation θ hθ eps heps v n

include T hreach hobs hν hresponse hdim

/-- Recognition also supplies the cyclicity needed for the cone interior. -/
 theorem spectral_A_cyclic :
    Submodule.span ℝ (Set.range (fun n : ℕ =>
      ((spectralSystem (weights θ) eps heps).A.toLinearMap ^ n)
        (spectralSystem (weights θ) eps heps).e)) = ⊤ :=
  ObservationCones.A_cyclic_of_reachable_top _
    (Realization.reachable_eq_top_of_finrank_eq _ T hreach hobs hν hresponse
      ((finrank_coordinates m).trans hdim))

 theorem spectral_antiperiod (N : ℕ) (hanti : T.X.toLinearMap ^ N = -LinearMap.id) :
    (spectralSystem (weights θ) eps heps).X.toLinearMap ^ N = -LinearMap.id := by
  let F := spectralHom θ eps heps T hreach hobs hν hresponse hdim
  apply LinearMap.ext
  intro v
  apply (spectralEquiv θ eps heps T hreach hobs hν hresponse hdim).injective
  change F.toLinearMap (((spectralSystem (weights θ) eps heps).X.toLinearMap ^ N) v) =
    F.toLinearMap (-v)
  rw [F.map_X_pow,hanti,map_neg]
  rfl

 theorem spectral_least_antiperiod (N : ℕ)
    (hleast : ∀ k, 0 < k → T.X.toLinearMap ^ k = -LinearMap.id → N ≤ k) :
    ∀ k, 0 < k → (spectralSystem (weights θ) eps heps).X.toLinearMap ^ k =
      -LinearMap.id → N ≤ k := by
  intro k hk hanti
  apply hleast k hk
  let F := spectralHom θ eps heps T hreach hobs hν hresponse hdim
  apply LinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := (spectralEquiv θ eps heps T hreach hobs hν hresponse hdim).surjective w
  change (T.X.toLinearMap ^ k) (F.toLinearMap v) = -F.toLinearMap v
  rw [← F.map_X_pow,hanti]
  simp only [LinearMap.neg_apply,LinearMap.id_apply,map_neg]

end Recognition

/-- Assemble the seven verified inequalities directly on the actual target
floor. The source period and cyclicity are derived from its response
dictionary, and the resulting cone is its literal linear image. -/
def DecoupledData.toTargetEvenPhased {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {θ : Fin m → ℝ} {eps : Vec m} {N : ℕ} {Cu Ce : PointedCone ℝ (Vec m)}
    (K : DecoupledData θ eps N Cu Ce)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi) (heps : total eps = 1)
    (hN : 2 ≤ N) (hUN : ∀ i, U (N : ℤ) (θ i) = 0)
    (hCu : IsClosed (Cu : Set (Vec m))) (hCe : IsClosed (Ce : Set (Vec m)))
    (T : RankOneSystem W) (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : 1 = T.ν) (hresponse : (spectralSystem (weights θ) eps heps).response = T.response)
    (hdim : 2*m = Module.finrank ℝ W)
    (hanti : T.X.toLinearMap ^ N = -LinearMap.id)
    (hleast : ∀ k, 0 < k → T.X.toLinearMap ^ k = -LinearMap.id → N ≤ k) :
    ConeSystems.EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
      T.e T.c T.h T.φ N := by
  let F := spectralHom θ eps heps T hreach hobs hν hresponse hdim
  have hbij : Function.Bijective F.toLinearMap :=
    (spectralEquiv θ eps heps T hreach hobs hν hresponse hdim).bijective
  exact F.evenPhasedMap hbij F.toLinearMap.continuous_of_finiteDimensional
    (LinearEquiv.ofBijective F.toLinearMap hbij).symm.toLinearMap.continuous_of_finiteDimensional
    (K.evenPhased hθ heps hN hUN hCu hCe
      (spectral_antiperiod θ eps heps T hreach hobs hν hresponse hdim N hanti)
      (spectral_least_antiperiod θ eps heps T hreach hobs hν hresponse hdim N hleast)
      (spectral_A_cyclic θ eps heps T hreach hobs hν hresponse hdim))

end HGM.Dwork
