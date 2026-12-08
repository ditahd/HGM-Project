import HGM.Core.Signature.CyclotomicCore
import HGM.Core.Hyperbolic.HoroballCusp
import HGM.Core.Hyperbolic.CollarThinness
import HGM.Lorentzian.Classification.PolynomialModel

/-!
# Shared Cyclotomic-Triple, Sylvester-Signature, and Orbit-Lattice Bridge

This module supplies reusable infrastructure across Part II
(*Lorentzian hypergeometric monodromy groups in dimension at least five are thin*):

1. **Cyclotomic core polynomials & triples (`cyclotomicDefect`, `mkCycTriple`)**: builds `HGM.CorePoly`,
   `HGM.Triple`, `T.Admissible`, and `T.UnitCircle` automatically from disjoint lists of cyclotomic
   orders `m ≥ 3`.
2. **Pigeonhole infinite-index escape (`index_eq_zero_of_tail_escape`)**: if an element `h` in a
   group `G` satisfies `h ^ k ∉ H` for all `k ≥ N₀`, then `H.index = 0`.
3. **Sign-flip bridges (`negIntOrth`, `index_closure_neg_right_eq_zero`,
   `index_closure_neg_left_eq_zero`)**: transfers infinite index freely between `⟨U, X⟩`,
   `⟨U, -X⟩ = ⟨U, B⟩`, and `⟨-U, X⟩ = ⟨J, X⟩` inside `IntOrthGroup G`.
4. **Universal rational orbit-basis bridge (`thin_of_intOrth_index_eq_zero`,
   `thin_of_intOrth_JX_index_eq_zero`)**: connects any odd-degree integral triple `(T, P, Q)` with
   `|δ| > 2` to an arbitrary nondegenerate symmetric integer matrix `G` and `X, U ∈ IntOrthGroup G`
   via the cyclic `X`-orbit basis, yielding `HGM.CompanionCoordinates.Thin`.
5. **Exact Sylvester signature (`hasLorentzSignature_of_sylvester`)**: certifies
   `T.HasLorentzSignature 1` from an explicit integer congruence `Sᵀ G S = diag(d)` with
   `d 0 > 0` and `d i < 0` for `i > 0`.
-/

noncomputable section

open Polynomial Matrix
open HGM.Core.HoroballCusp
open scoped BigOperators

namespace HGM.Lorentzian.OrbitBridge

/-! ### 1. Cyclotomic core polynomials and triples -/

/-- Integer cyclotomic product `∏_{m ∈ ms} Φ_m(X)` in `ℤ[X]`. -/
def cycProdZ (ms : List ℕ) : ℤ[X] :=
  (ms.map fun m => Polynomial.cyclotomic m ℤ).prod

/-- Real cyclotomic product `∏_{m ∈ ms} Φ_m(X)` in `ℝ[X]`. -/
def cycProdR (ms : List ℕ) : ℝ[X] :=
  (ms.map fun m => Polynomial.cyclotomic m ℝ).prod

theorem cycProdZ_map_real (ms : List ℕ) :
    (cycProdZ ms).map (Int.castRingHom ℝ) = cycProdR ms :=
  HGM.CyclotomicCore.map_cyclotomic_product ms

theorem cyclotomic_eval_one_ne_zero_real {m : ℕ} (hm : 3 ≤ m) :
    (Polynomial.cyclotomic m ℝ).eval 1 ≠ 0 := by
  intro h
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero (m : ℂ) := inferInstance
  have hz : (Polynomial.cyclotomic m ℂ).IsRoot (1 : ℂ) := by
    rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic m (algebraMap ℝ ℂ),
      Polynomial.eval_map]
    have h1 : (1 : ℂ) = algebraMap ℝ ℂ 1 := by simp
    have hev := Polynomial.hom_eval₂ (Polynomial.cyclotomic m ℝ) (RingHom.id ℝ) (algebraMap ℝ ℂ) 1
    simp only [RingHom.comp_id] at hev
    rw [h1, ← hev]
    change algebraMap ℝ ℂ ((Polynomial.cyclotomic m ℝ).eval 1) = 0
    rw [h, map_zero]
  have hprim : IsPrimitiveRoot (1 : ℂ) m := (Polynomial.isRoot_cyclotomic_iff (R := ℂ)).mp hz
  have hdvd : m ∣ 1 := hprim.dvd_of_pow_eq_one 1 (by norm_num)
  have hle : m ≤ 1 := Nat.le_of_dvd (by decide) hdvd
  omega

theorem cyclotomic_eval_neg_one_ne_zero_real {m : ℕ} (hm : 3 ≤ m) :
    (Polynomial.cyclotomic m ℝ).eval (-1) ≠ 0 := by
  intro h
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero (m : ℂ) := inferInstance
  have hz : (Polynomial.cyclotomic m ℂ).IsRoot (-1 : ℂ) := by
    rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic m (algebraMap ℝ ℂ),
      Polynomial.eval_map]
    have h1 : (-1 : ℂ) = algebraMap ℝ ℂ (-1) := by simp
    have hev := Polynomial.hom_eval₂ (Polynomial.cyclotomic m ℝ) (RingHom.id ℝ) (algebraMap ℝ ℂ) (-1)
    simp only [RingHom.comp_id] at hev
    rw [h1, ← hev]
    change algebraMap ℝ ℂ ((Polynomial.cyclotomic m ℝ).eval (-1)) = 0
    rw [h, map_zero]
  have hprim : IsPrimitiveRoot (-1 : ℂ) m := (Polynomial.isRoot_cyclotomic_iff (R := ℂ)).mp hz
  have hdvd : m ∣ 2 := hprim.dvd_of_pow_eq_one 2 (by norm_num)
  have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private theorem reverse_one_real : (1 : ℝ[X]).reverse = 1 := by
  ext i
  rw [Polynomial.coeff_reverse, Polynomial.natDegree_one]
  by_cases hi : i = 0
  · subst hi; simp
  · rw [Polynomial.revAt_eq_self_of_lt (Nat.pos_of_ne_zero hi)]

private theorem defectFactor_reverse (θ : HGM.FunctionGroup.Angle) :
    (HGM.FunctionGroup.defectFactor θ).reverse = HGM.FunctionGroup.defectFactor θ := by
  have hdeg : (HGM.FunctionGroup.defectFactor θ).natDegree = 2 :=
    HGM.FunctionGroup.defectFactor_natDegree θ
  ext i
  rw [Polynomial.coeff_reverse, hdeg]
  by_cases hi : i ≤ 2
  · rw [Polynomial.revAt_le hi]
    unfold HGM.FunctionGroup.defectFactor
    interval_cases i <;> simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · rw [Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hi)]

private theorem defectProduct_reverse (n : HGM.FunctionGroup.Angle →₀ ℕ) :
    (HGM.FunctionGroup.defectProduct n).reverse = HGM.FunctionGroup.defectProduct n := by
  classical
  induction n using Finsupp.induction with
  | zero =>
    rw [show HGM.FunctionGroup.defectProduct 0 = 1 by simp [HGM.FunctionGroup.defectProduct],
      reverse_one_real]
  | single_add θ k f hθ hk ih =>
    have hadd : HGM.FunctionGroup.defectProduct (Finsupp.single θ k + f) =
        HGM.FunctionGroup.defectFactor θ ^ k * HGM.FunctionGroup.defectProduct f := by
      unfold HGM.FunctionGroup.defectProduct
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      congr 1
      exact Finsupp.prod_single_index (pow_zero _)
    rw [hadd, Polynomial.reverse_mul_of_domain, ih]
    congr 1
    clear hk hadd hθ ih f
    induction k with
    | zero => rw [pow_zero, reverse_one_real]
    | succ k ihk =>
      rw [pow_succ, Polynomial.reverse_mul_of_domain, ihk, defectFactor_reverse]

/-- Every cyclotomic polynomial `Φ_m` with `m ≥ 3` defines an `HGM.CorePoly`. -/
def cyclotomicDefect (m : ℕ) (hm : 3 ≤ m) : HGM.CorePoly where
  poly := Polynomial.cyclotomic m ℝ
  monic := Polynomial.cyclotomic.monic m ℝ
  reciprocal := by
    have huc := HGM.CyclotomicCore.cyclotomic_unitCircleRoots m (by omega)
    obtain ⟨n, hn⟩ := HGM.UnitCircle.exists_corePolyProduct (Polynomial.cyclotomic.monic m ℝ) huc
      (cyclotomic_eval_one_ne_zero_real hm) (cyclotomic_eval_neg_one_ne_zero_real hm)
    rw [hn, defectProduct_reverse]
  even_degree := by
    rw [Polynomial.natDegree_cyclotomic]
    exact Nat.totient_even (by omega)
  at_one_ne_zero := cyclotomic_eval_one_ne_zero_real hm
  at_neg_one_ne_zero := cyclotomic_eval_neg_one_ne_zero_real hm

/-- Finite product of cyclotomic core polynomials `Φ_m` (`m ≥ 3`). -/
def cycProdDefect : (ms : List ℕ) → (∀ m ∈ ms, 3 ≤ m) → HGM.CorePoly
  | [], _ => HGM.CorePoly.one
  | m :: ms, hms =>
    (cyclotomicDefect m (hms m (by simp))).mul
      (cycProdDefect ms (fun k hk => hms k (List.mem_cons_of_mem _ hk)))

theorem cycProdDefect_poly (ms : List ℕ) (hms : ∀ m ∈ ms, 3 ≤ m) :
    (cycProdDefect ms hms).poly = cycProdR ms := by
  induction ms with
  | nil => simp [cycProdDefect, cycProdR]
  | cons m ms ih =>
    simp only [cycProdDefect, HGM.CorePoly.mul_poly, cyclotomicDefect, cycProdR,
      List.map_cons, List.prod_cons]
    rw [ih]; rfl

theorem cycProdDefect_unitCircle (ms : List ℕ) (hms : ∀ m ∈ ms, 3 ≤ m) :
    HGM.UnitCircle.UnitCircleRoots (cycProdDefect ms hms).poly := by
  rw [cycProdDefect_poly]
  exact HGM.CyclotomicCore.cyclotomicProduct_unitCircleRoots ⟨ms, hms, rfl⟩

theorem cycProdDefect_natDegree (ms : List ℕ) (hms : ∀ m ∈ ms, 3 ≤ m) :
    (cycProdDefect ms hms).poly.natDegree = (ms.map Nat.totient).sum := by
  rw [cycProdDefect_poly]
  induction ms with
  | nil => simp [cycProdR]
  | cons m ms ih =>
    have hcons : cycProdR (m :: ms) = Polynomial.cyclotomic m ℝ * cycProdR ms := by
      simp [cycProdR]
    have h1 : Polynomial.cyclotomic m ℝ ≠ 0 := Polynomial.cyclotomic_ne_zero m ℝ
    have h2 : cycProdR ms ≠ 0 := by
      rw [← cycProdDefect_poly ms (fun k hk => hms k (List.mem_cons_of_mem _ hk))]
      exact (cycProdDefect ms _).ne_zero
    rw [hcons, Polynomial.natDegree_mul h1 h2, Polynomial.natDegree_cyclotomic,
      ih (fun k hk => hms k (List.mem_cons_of_mem _ hk)), List.map_cons, List.sum_cons]

/-- Distinct cyclotomic polynomials are coprime in `ℝ[X]`. -/
theorem isCoprime_cyclotomic_real {m₁ m₂ : ℕ} (h1 : 0 < m₁) (h2 : 0 < m₂) (hne : m₁ ≠ m₂) :
    IsCoprime (Polynomial.cyclotomic m₁ ℝ) (Polynomial.cyclotomic m₂ ℝ) := by
  rw [← EuclideanDomain.gcd_isUnit_iff]
  set g := EuclideanDomain.gcd (Polynomial.cyclotomic m₁ ℝ) (Polynomial.cyclotomic m₂ ℝ)
  have hg_ne : g ≠ 0 := by
    intro h0
    have h10 : Polynomial.cyclotomic m₁ ℝ = 0 := zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left _ _)
    exact Polynomial.cyclotomic_ne_zero m₁ ℝ h10
  by_contra hnu
  have hdeg : 0 < g.degree := by
    have hne0 : g.natDegree ≠ 0 := by
      intro hd0
      apply hnu
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hg_ne, hd0]
      rfl
    rw [Polynomial.degree_eq_natDegree hg_ne]
    exact_mod_cast Nat.pos_of_ne_zero hne0
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ g hdeg.ne'
  have hroot : ∀ {m : ℕ}, 0 < m → g ∣ Polynomial.cyclotomic m ℝ → IsPrimitiveRoot z m := by
    intro m hm hdvd
    haveI : NeZero m := ⟨hm.ne'⟩
    haveI : NeZero (m : ℂ) := inferInstance
    obtain ⟨q, hq⟩ := hdvd
    have hzm : aeval z (Polynomial.cyclotomic m ℝ) = 0 := by
      rw [hq, map_mul, hz, zero_mul]
    have hzr : (Polynomial.cyclotomic m ℂ).IsRoot z := by
      simpa only [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic m (algebraMap ℝ ℂ),
        Polynomial.eval_map, Polynomial.aeval_def] using hzm
    exact (Polynomial.isRoot_cyclotomic_iff (R := ℂ)).mp hzr
  have hr1 : IsPrimitiveRoot z m₁ := hroot h1 (EuclideanDomain.gcd_dvd_left _ _)
  have hr2 : IsPrimitiveRoot z m₂ := hroot h2 (EuclideanDomain.gcd_dvd_right _ _)
  exact hne (hr1.unique hr2)

theorem isCoprime_cycProdR {ms₁ ms₂ : List ℕ}
    (h1 : ∀ m ∈ ms₁, 3 ≤ m) (h2 : ∀ m ∈ ms₂, 3 ≤ m)
    (hdisj : ∀ m ∈ ms₁, m ∉ ms₂) :
    IsCoprime (cycProdR ms₁) (cycProdR ms₂) := by
  induction ms₁ with
  | nil =>
    rw [show cycProdR [] = 1 by simp [cycProdR]]
    exact isCoprime_one_left
  | cons m ms ih =>
    rw [show cycProdR (m :: ms) = Polynomial.cyclotomic m ℝ * cycProdR ms by simp [cycProdR]]
    apply IsCoprime.mul_left
    · have hm : 3 ≤ m := h1 m (by simp)
      have hm_not : m ∉ ms₂ := hdisj m (by simp)
      clear ih h1 hdisj
      induction ms₂ with
      | nil =>
        rw [show cycProdR [] = 1 by simp [cycProdR]]
        exact isCoprime_one_right
      | cons k ks ihk =>
        rw [show cycProdR (k :: ks) = Polynomial.cyclotomic k ℝ * cycProdR ks by simp [cycProdR]]
        have hk : 3 ≤ k := h2 k (by simp)
        have hmk : m ≠ k := fun h => hm_not (h ▸ by simp)
        exact (isCoprime_cyclotomic_real (by omega) (by omega) hmk).mul_right
          (ihk (fun r hr => h2 r (List.mem_cons_of_mem _ hr))
            (fun h => hm_not (List.mem_cons_of_mem _ h)))
    · exact ih (fun r hr => h1 r (List.mem_cons_of_mem _ hr))
        (fun r hr => hdisj r (List.mem_cons_of_mem _ hr))

/-- Build an admissible unit-circle `HGM.Triple` from disjoint lists of cyclotomic orders `m ≥ 3`
and dimension `d`. -/
def mkCycTriple (ms_p ms_q : List ℕ) (d : ℕ)
    (hp3 : ∀ m ∈ ms_p, 3 ≤ m) (hq3 : ∀ m ∈ ms_q, 3 ≤ m)
    (hdisj : ∀ m ∈ ms_p, m ∉ ms_q)
    (hdp : (ms_p.map Nat.totient).sum < d)
    (hdq : (ms_q.map Nat.totient).sum < d) : HGM.Triple where
  p := cycProdDefect ms_p hp3
  q := cycProdDefect ms_q hq3
  d := d
  coprime := by
    rw [cycProdDefect_poly, cycProdDefect_poly]
    exact isCoprime_cycProdR hp3 hq3 hdisj
  p_degree_lt := by rw [cycProdDefect_natDegree]; exact hdp
  q_degree_le := by rw [cycProdDefect_natDegree]; omega

theorem mkCycTriple_admissible (ms_p ms_q : List ℕ) (d : ℕ)
    (hp3 : ∀ m ∈ ms_p, 3 ≤ m) (hq3 : ∀ m ∈ ms_q, 3 ≤ m)
    (hdisj : ∀ m ∈ ms_p, m ∉ ms_q)
    (hdp : (ms_p.map Nat.totient).sum < d)
    (hdq : (ms_q.map Nat.totient).sum < d) :
    (mkCycTriple ms_p ms_q d hp3 hq3 hdisj hdp hdq).Admissible := by
  rw [HGM.Triple.admissible_iff]
  change (cycProdDefect ms_q hq3).poly.natDegree < d
  rw [cycProdDefect_natDegree]; exact hdq

theorem mkCycTriple_unitCircle (ms_p ms_q : List ℕ) (d : ℕ)
    (hp3 : ∀ m ∈ ms_p, 3 ≤ m) (hq3 : ∀ m ∈ ms_q, 3 ≤ m)
    (hdisj : ∀ m ∈ ms_p, m ∉ ms_q)
    (hdp : (ms_p.map Nat.totient).sum < d)
    (hdq : (ms_q.map Nat.totient).sum < d) :
    (mkCycTriple ms_p ms_q d hp3 hq3 hdisj hdp hdq).UnitCircle :=
  ⟨cycProdDefect_unitCircle ms_p hp3, cycProdDefect_unitCircle ms_q hq3⟩

theorem mkCycTriple_p_map (ms_p ms_q : List ℕ) (d : ℕ)
    (hp3 : ∀ m ∈ ms_p, 3 ≤ m) (hq3 : ∀ m ∈ ms_q, 3 ≤ m)
    (hdisj : ∀ m ∈ ms_p, m ∉ ms_q)
    (hdp : (ms_p.map Nat.totient).sum < d)
    (hdq : (ms_q.map Nat.totient).sum < d) :
    (cycProdZ ms_p).map (Int.castRingHom ℝ) =
      (mkCycTriple ms_p ms_q d hp3 hq3 hdisj hdp hdq).p.poly := by
  rw [cycProdZ_map_real, mkCycTriple, cycProdDefect_poly]

theorem mkCycTriple_q_map (ms_p ms_q : List ℕ) (d : ℕ)
    (hp3 : ∀ m ∈ ms_p, 3 ≤ m) (hq3 : ∀ m ∈ ms_q, 3 ≤ m)
    (hdisj : ∀ m ∈ ms_p, m ∉ ms_q)
    (hdp : (ms_p.map Nat.totient).sum < d)
    (hdq : (ms_q.map Nat.totient).sum < d) :
    (cycProdZ ms_q).map (Int.castRingHom ℝ) =
      (mkCycTriple ms_p ms_q d hp3 hq3 hdisj hdp hdq).q.poly := by
  rw [cycProdZ_map_real, mkCycTriple, cycProdDefect_poly]

/-! ### 2. Pigeonhole infinite-index escape -/

/-- If `h ^ k ∉ H` for every `k ≥ N₀` (with `N₀ ≥ 1`), then `H` has infinite index (`H.index = 0`). -/
theorem index_eq_zero_of_tail_escape {G : Type*} [Group G] (H : Subgroup G) (h : G)
    (N₀ : ℕ) (_hN₀ : 1 ≤ N₀) (hesc : ∀ k : ℕ, N₀ ≤ k → h ^ k ∉ H) :
    H.index = 0 := by
  by_contra hne
  haveI : H.FiniteIndex := ⟨hne⟩
  haveI : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨i, j, hij, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => QuotientGroup.mk (s := H) (h ^ k))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hmem : (h ^ i)⁻¹ * h ^ j ∈ H := QuotientGroup.eq.mp heq
  have hpow : (h ^ i)⁻¹ * h ^ j = h ^ (j - i) := by
    have hadd : i + (j - i) = j := Nat.add_sub_of_le hlt.le
    conv_lhs => rw [← hadd]
    rw [pow_add, inv_mul_cancel_left]
  rw [hpow] at hmem
  have hd : 1 ≤ j - i := by omega
  have hmul : (h ^ (j - i)) ^ N₀ ∈ H := H.pow_mem hmem N₀
  rw [← pow_mul] at hmul
  have hge : N₀ ≤ (j - i) * N₀ := Nat.le_mul_of_pos_left N₀ (by omega)
  exact hesc ((j - i) * N₀) hge hmul

/-! ### 3. Sign-flip bridges and nondegeneracy in `IntOrthGroup G` -/

/-- The central involution `-I` in `IntOrthGroup G`. -/
def negIntOrth {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : IntOrthGroup G :=
  ⟨LinearEquiv.neg ℚ,
   fun u v => by simp,
   fun x => by
     constructor
     · intro hx i; obtain ⟨z, hz⟩ := hx i
       exact ⟨-z, by change (-(z : ℚ)) = x i; have : (z : ℚ) = -x i := hz; linarith⟩
     · intro hx i; obtain ⟨z, hz⟩ := hx i
       exact ⟨-z, by change (-(z : ℚ)) = -x i; linarith⟩⟩

theorem negIntOrth_apply {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℚ) :
    (negIntOrth G).val x = -x := rfl

theorem negIntOrth_mul_comm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (g : IntOrthGroup G) :
    negIntOrth G * g = g * negIntOrth G := by
  apply Subtype.ext; apply LinearEquiv.ext; intro x
  change -(g.val x) = g.val (-x); rw [map_neg]

theorem negIntOrth_sq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) :
    negIntOrth G * negIntOrth G = 1 := by
  apply Subtype.ext; apply LinearEquiv.ext; intro x
  change -(-x) = x; simp

/-- Sign-flipping the second generator preserves infinite index in `IntOrthGroup G`. -/
theorem index_closure_neg_right_eq_zero {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    {U X : IntOrthGroup G}
    (hidx : (Subgroup.closure ({U, X} : Set (IntOrthGroup G))).index = 0) :
    (Subgroup.closure ({U, negIntOrth G * X} : Set (IntOrthGroup G))).index = 0 := by
  let H₁ : Subgroup (IntOrthGroup G) := Subgroup.closure ({U, X} : Set (IntOrthGroup G))
  let H₂ : Subgroup (IntOrthGroup G) :=
    Subgroup.closure ({U, negIntOrth G * X} : Set (IntOrthGroup G))
  let K : Subgroup (IntOrthGroup G) :=
    Subgroup.closure ({U, X, negIntOrth G} : Set (IntOrthGroup G))
  have hH₁K : H₁ ≤ K := Subgroup.closure_mono (by intro g hg; rcases hg with rfl | rfl <;> simp)
  have hH₂K : H₂ ≤ K := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · exact K.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  have hK_cov : ∀ g ∈ K, g ∈ H₁ ∨ negIntOrth G * g ∈ H₁ := by
    let M : Subgroup (IntOrthGroup G) :=
      { carrier := {g | g ∈ H₁ ∨ negIntOrth G * g ∈ H₁}
        one_mem' := Or.inl H₁.one_mem
        mul_mem' := by
          rintro a b (ha | ha) (hb | hb)
          · exact Or.inl (H₁.mul_mem ha hb)
          · refine Or.inr ?_
            rw [← mul_assoc, negIntOrth_mul_comm, mul_assoc]
            exact H₁.mul_mem ha hb
          · refine Or.inr ?_; rw [← mul_assoc]; exact H₁.mul_mem ha hb
          · refine Or.inl ?_
            have h1 := H₁.mul_mem ha hb
            rw [mul_assoc, ← mul_assoc a (negIntOrth G) b, ← negIntOrth_mul_comm G a,
              ← mul_assoc, ← mul_assoc, negIntOrth_sq, one_mul] at h1
            exact h1
        inv_mem' := by
          rintro a (ha | ha)
          · exact Or.inl (H₁.inv_mem ha)
          · refine Or.inr ?_
            have h1 := H₁.inv_mem ha
            rw [_root_.mul_inv_rev, show (negIntOrth G)⁻¹ = negIntOrth G from
              inv_eq_of_mul_eq_one_left (negIntOrth_sq G), ← negIntOrth_mul_comm] at h1
            exact h1 }
    have hle : K ≤ M := by
      rw [Subgroup.closure_le]
      rintro g (rfl | rfl | rfl)
      · exact Or.inl (Subgroup.subset_closure (by simp))
      · exact Or.inl (Subgroup.subset_closure (by simp))
      · exact Or.inr (by rw [negIntOrth_sq]; exact H₁.one_mem)
    exact fun g hg => hle hg
  have hrel_fin : H₁.relIndex K ≠ 0 := by
    let negK : K := ⟨negIntOrth G, Subgroup.subset_closure (by simp)⟩
    let f : Bool → K ⧸ H₁.subgroupOf K := fun b =>
      if b then QuotientGroup.mk (s := H₁.subgroupOf K) (1 : K)
      else QuotientGroup.mk (s := H₁.subgroupOf K) negK
    have hsurj : Function.Surjective f := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H g =>
        rcases hK_cov g.val g.property with h1 | h2
        · refine ⟨true, ?_⟩
          change QuotientGroup.mk (s := H₁.subgroupOf K) (1 : K) = QuotientGroup.mk g
          rw [QuotientGroup.eq]
          change ((1 : K)⁻¹ * g).val ∈ H₁
          simpa using h1
        · refine ⟨false, ?_⟩
          change QuotientGroup.mk (s := H₁.subgroupOf K) negK = QuotientGroup.mk g
          rw [QuotientGroup.eq]
          change negK⁻¹.val * g.val ∈ H₁
          have hinv : negK⁻¹.val = negIntOrth G :=
            inv_eq_of_mul_eq_one_left (negIntOrth_sq G)
          rw [hinv]; exact h2
    haveI : Finite (K ⧸ H₁.subgroupOf K) := Finite.of_surjective f hsurj
    change (H₁.subgroupOf K).index ≠ 0
    exact Subgroup.index_ne_zero_of_finite
  have hK_idx : K.index = 0 := by
    have hmul := Subgroup.relIndex_mul_index hH₁K
    rw [hidx] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hrel_fin
  have hmul2 := Subgroup.relIndex_mul_index hH₂K
  rw [hK_idx, mul_zero] at hmul2
  exact hmul2.symm

/-- Sign-flipping the first generator (`J = -U` vs `U`) preserves infinite index in `IntOrthGroup G`. -/
theorem index_closure_neg_left_eq_zero {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    {U X : IntOrthGroup G}
    (hidx : (Subgroup.closure ({negIntOrth G * U, X} : Set (IntOrthGroup G))).index = 0) :
    (Subgroup.closure ({U, X} : Set (IntOrthGroup G))).index = 0 := by
  have h1 : ({negIntOrth G * U, X} : Set (IntOrthGroup G)) = {X, negIntOrth G * U} :=
    Set.pair_comm _ _
  have h2 : ({U, X} : Set (IntOrthGroup G)) = {X, U} := Set.pair_comm _ _
  rw [h1] at hidx
  have h3 := index_closure_neg_right_eq_zero hidx
  rw [← mul_assoc, negIntOrth_sq, one_mul, ← h2] at h3
  exact h3

/-- Explicit integer adjugate/scaled inverse certifies nondegeneracy of `matBilin ℚ G`. -/
theorem matBilin_nondegenerate_of_inv {n : ℕ} {G G_inv : Matrix (Fin n) (Fin n) ℤ} {d : ℤ}
    (hd : d ≠ 0) (hG : G.transpose = G)
    (hinv : ∀ i j : Fin n, intMatMul G G_inv i j = (if i = j then d else 0)) :
    (matBilin ℚ G).Nondegenerate := by
  have hZ : G * G_inv = d • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext i j
    have h := hinv i j
    rw [intMatMul_eq_mul] at h
    simpa [Matrix.one_apply] using h
  have hQ : G.map (Int.castRingHom ℚ) * G_inv.map (Int.castRingHom ℚ) =
      (d : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    rw [← Matrix.map_mul, hZ]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, eq_intCast]
    split_ifs <;> simp
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hleft : ∀ x : Fin n → ℚ, (∀ y, matBilin ℚ G x y = 0) → x = 0 := by
    intro x hx
    have hGx : (G.map (Int.castRingHom ℚ)).mulVec x = 0 := by
      ext i
      have h0 := hx (Pi.single i 1)
      have heq : matBilin ℚ G x (Pi.single i 1) = (G.map (Int.castRingHom ℚ)).mulVec x i := by
        simp only [matBilin, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        apply Finset.sum_congr rfl; intro j _
        have hji : G j i = G i j := congrFun (congrFun hG i) j
        simp [hji, mul_comm]
      rw [← heq]; exact h0
    have hmul : (G_inv.map (Int.castRingHom ℚ)).transpose.mulVec
        ((G.map (Int.castRingHom ℚ)).mulVec x) = 0 := by
      rw [hGx, Matrix.mulVec_zero]
    have hQT : (G_inv.map (Int.castRingHom ℚ)).transpose * (G.map (Int.castRingHom ℚ)) =
        (d : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      have hsym : (G.map (Int.castRingHom ℚ)).transpose = G.map (Int.castRingHom ℚ) := by
        rw [← Matrix.transpose_map, hG]
      have ht := congrArg Matrix.transpose hQ
      rw [Matrix.transpose_mul, hsym, Matrix.transpose_smul, Matrix.transpose_one] at ht
      exact ht
    rw [Matrix.mulVec_mulVec, hQT, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact (smul_eq_zero.mp hmul).resolve_left hdQ
  refine ⟨hleft, fun y hy => hleft y fun x => ?_⟩
  rw [(matBilin_isSymm ℚ hG).eq y x]; exact hy x

/-! ### 4. Orbit-basis matrix builders and universal thinness bridge -/

/-- Integer polynomial with coefficient vector `v : Fin (n + 1) → ℤ`. -/
def polyOfVec {n : ℕ} (v : Fin (n + 1) → ℤ) : ℤ[X] :=
  ∑ i : Fin (n + 1), C (v i) * X ^ i.val

theorem coeff_polyOfVec {n : ℕ} (v : Fin (n + 1) → ℤ) (k : ℕ) :
    (polyOfVec v).coeff k = if hk : k ≤ n then v ⟨k, by omega⟩ else 0 := by
  unfold polyOfVec
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ n
  · rw [dif_pos hk, Finset.sum_eq_single (⟨k, by omega⟩ : Fin (n + 1))]
    · simp
    · intro i _ hne
      have : k ≠ i.val := fun h => hne (Fin.ext h.symm)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [dif_neg hk]
    apply Finset.sum_eq_zero; intro i _
    have : k ≠ i.val := by omega
    simp [this]

/-- Symmetric Toeplitz orbit Gram matrix `(q_{|i - j|})_{i, j}`. -/
def orbGramMat {n : ℕ} (q : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => q ⟨Int.natAbs ((i.val : ℤ) - (j.val : ℤ)), by omega⟩

/-- Companion shift matrix of `X` in the cyclic orbit basis `{e, Xe, ..., X^{n-1}e}`. -/
def orbXMat {n : ℕ} (d : Fin (n + 1) → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if j.val + 1 < n then (if i.val = j.val + 1 then 1 else 0)
    else d ⟨i.val, by omega⟩

/-- Matrix of the Cartan reflection `U = I - e Q(e, ·)` in the cyclic orbit basis. -/
def orbUMat {n : ℕ} (q : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i.val = 0 then q j else 0)

/-- Exact orbit-moment identification `Q(e, X^k e) = q_vec k` from the power-series recurrence. -/
theorem orbit_moments_eq {n : ℕ}
    (T : HGM.Triple) (hodd : Odd T.d) (hd : T.d = n)
    (delta_vec negF_vec : Fin (n + 1) → ℤ) (q_vec : Fin n → ℤ)
    (hΔ : (polyOfVec delta_vec).map (Int.castRingHom ℝ) = T.delta)
    (hN : (polyOfVec negF_vec).map (Int.castRingHom ℝ) = -(T.f.comp (-X)))
    (hd0 : delta_vec ⟨0, by omega⟩ = 1)
    (hrec : ∀ k : Fin n,
      (∑ j : Fin (k.val + 1), delta_vec ⟨j.val, by omega⟩ * q_vec ⟨k.val - j.val, by omega⟩) =
        delta_vec ⟨k.val, by omega⟩ + negF_vec ⟨k.val, by omega⟩) :
    ∀ k : ℕ, (hk : k < n) →
      T.orthogonalForm T.e ((T.system.X ^ k) T.e) = (q_vec ⟨k, hk⟩ : ℝ) := by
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
    have hTdel_coeff : ∀ (j : ℕ), (hj : j ≤ n) →
        T.delta.coeff j = (delta_vec ⟨j, by omega⟩ : ℝ) := by
      intro j hj
      rw [← hΔ, Polynomial.coeff_map, coeff_polyOfVec, dif_pos hj]; simp
    have hTN_coeff : (-(T.f.comp (-X))).coeff k = (negF_vec ⟨k, by omega⟩ : ℝ) := by
      rw [← hN, Polynomial.coeff_map, coeff_polyOfVec, dif_pos (by omega : k ≤ n)]; simp
    have hsum_split :
        (∑ j ∈ Finset.range (k + 1),
          PowerSeries.coeff j (T.delta : PowerSeries ℝ) *
            PowerSeries.coeff (k - j) (1 + T.functionSeries)) =
        T.orthogonalForm T.e ((T.system.X ^ k) T.e) +
          ∑ j : Fin k,
            (delta_vec ⟨j.val + 1, by omega⟩ : ℝ) * (q_vec ⟨k - (j.val + 1), by omega⟩ : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ]
      congr 1
      · rw [Fin.val_zero, Nat.sub_zero, Polynomial.coeff_coe, hTdel_coeff 0 (by omega), hd0,
          Int.cast_one, one_mul, HGM.Lorentzian.orthogonalForm_e_X_pow T hodd k]
      · apply Finset.sum_congr rfl; intro j _
        rw [Fin.val_succ, Polynomial.coeff_coe, hTdel_coeff (j.val + 1) (by omega),
          ← HGM.Lorentzian.orthogonalForm_e_X_pow T hodd (k - (j.val + 1)),
          ih (k - (j.val + 1)) (by omega) (by omega)]
    have hrecR : (q_vec ⟨k, hk⟩ : ℝ) +
        ∑ j : Fin k,
          (delta_vec ⟨j.val + 1, by omega⟩ : ℝ) * (q_vec ⟨k - (j.val + 1), by omega⟩ : ℝ) =
        (delta_vec ⟨k, by omega⟩ : ℝ) + (negF_vec ⟨k, by omega⟩ : ℝ) := by
      have hr := congrArg (Int.cast : ℤ → ℝ) (hrec ⟨k, hk⟩)
      push_cast at hr
      rw [Fin.sum_univ_succ] at hr
      simpa only [Fin.val_zero, Nat.sub_zero, hd0, Int.cast_one, one_mul, Fin.val_succ] using hr
    rw [hsum_split, hTdel_coeff k (by omega), hTN_coeff] at hcoeff_eq
    linarith

set_option maxHeartbeats 400000 in
/-- **Universal Rational Orbit-Lattice Bridge**: connects any odd-degree Zariski-dense integral
triple `(T, P, Q)` directly to any nondegenerate symmetric integer Gram matrix `G` and integer
isometries `X_elem, U_elem : IntOrthGroup G` matching the cyclic orbit matrices via `(B_den, B_col)`
and positive scale `scale`, transferring `(Subgroup.closure {U_elem, X_elem}).index = 0` to
`HGM.CompanionCoordinates.Thin T P Q hP hQ`. -/
theorem thin_of_intOrth_index_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (T : HGM.Triple) (hodd : Odd T.d) (hd : T.d = n)
    (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hdense : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ)
    (G : Matrix (Fin n) (Fin n) ℤ) (hG_nd : (matBilin ℚ G).Nondegenerate)
    (X_mat U_mat : Matrix (Fin n) (Fin n) ℤ)
    (X_elem U_elem : IntOrthGroup G)
    (hX_app : ∀ x : Fin n → ℚ, X_elem.val x = (X_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hU_app : ∀ x : Fin n → ℚ, U_elem.val x = (U_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hidx : (Subgroup.closure ({U_elem, X_elem} : Set (IntOrthGroup G))).index = 0)
    (B_den scale_num scale_den : ℕ) (hB_den : 0 < B_den)
    (hscale_num : 0 < scale_num) (hscale_den : 0 < scale_den)
    (B_col : Matrix (Fin n) (Fin n) ℤ)
    (delta_vec negF_vec : Fin (n + 1) → ℤ)
    (q_vec : Fin n → ℤ)
    (hΔ : (polyOfVec delta_vec).map (Int.castRingHom ℝ) = T.delta)
    (hN : (polyOfVec negF_vec).map (Int.castRingHom ℝ) = -(T.f.comp (-X)))
    (hd0 : delta_vec ⟨0, by omega⟩ = 1)
    (hdn : delta_vec ⟨n, by omega⟩ = -1)
    (hrec : ∀ k : Fin n,
      (∑ j : Fin (k.val + 1), delta_vec ⟨j.val, by omega⟩ * q_vec ⟨k.val - j.val, by omega⟩) =
        delta_vec ⟨k.val, by omega⟩ + negF_vec ⟨k.val, by omega⟩)
    (hG_eq : ∀ i j : Fin n,
      (scale_den : ℤ) * intMatMul (intMatMul B_col.transpose (orbGramMat q_vec)) B_col i j =
        ((scale_num * B_den * B_den : ℕ) : ℤ) * G i j)
    (hX_eq : ∀ i j : Fin n,
      intMatMul (orbXMat delta_vec) B_col i j = intMatMul B_col X_mat i j)
    (hU_eq : ∀ i j : Fin n,
      intMatMul (orbUMat q_vec) B_col i j = intMatMul B_col U_mat i j) :
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  let Pq := P.map (Int.castRingHom ℚ)
  let Qq := Q.map (Int.castRingHom ℚ)
  have hPq : Pq.map (Rat.castHom ℝ) = T.p.poly := (HGM.Triple.intPolynomial_map_rat_real P).trans hP
  have hQq : Qq.map (Rat.castHom ℝ) = T.q.poly := (HGM.Triple.intPolynomial_map_rat_real Q).trans hQ
  have hq_val := orbit_moments_eq T hodd hd delta_vec negF_vec q_vec hΔ hN hd0 hrec
  have hB_mem : T.system.B ∈ T.modelGeneratedGroup := Subgroup.subset_closure (by simp)
  have hA_mem : T.system.A ∈ T.modelGeneratedGroup := Subgroup.subset_closure (by simp)
  have hU_mem : T.system.U ∈ T.modelGeneratedGroup := by
    have hUeq : T.system.U = T.system.A * T.system.B⁻¹ := by
      rw [HGM.PingPong.A_eq_U_mul_B]; group
    rw [hUeq]; exact T.modelGeneratedGroup.mul_mem hA_mem (T.modelGeneratedGroup.inv_mem hB_mem)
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
    rw [hpow]
    exact T.rationalStates.smul_mem ((-1 : ℚ) ^ k) hBk
  let b : Fin n → T.rationalStates := fun k => ⟨(T.system.X ^ k.val) T.e, hb_rat k.val⟩
  have hGram_b : ∀ i j : Fin n,
      T.integralOrthogonalForm P Q hP hQ (b i) (b j) = (orbGramMat q_vec i j : ℚ) := by
    intro i j
    apply Rat.cast_injective (α := ℝ)
    rw [T.integralOrthogonalForm_cast P Q hP hQ (b i) (b j)]
    change T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
      ((q_vec ⟨Int.natAbs ((i.val : ℤ) - (j.val : ℤ)), by omega⟩ : ℤ) : ℝ)
    rcases le_or_gt i.val j.val with hij | hji
    · have h1 : T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
          T.orthogonalForm T.e ((T.system.X ^ (j.val - i.val)) T.e) := by
        have hpow : (T.system.X ^ j.val) T.e = (T.system.X ^ i.val) ((T.system.X ^ (j.val - i.val)) T.e) := by
          rw [← LinearEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hij]
        rw [hpow, HGM.Lorentzian.orthogonalForm_X_pow]
      rw [h1, hq_val (j.val - i.val) (by omega)]
      congr 2; exact Fin.ext (by dsimp only; omega)
    · have h1 : T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
          T.orthogonalForm T.e ((T.system.X ^ (i.val - j.val)) T.e) := by
        rw [HGM.Lorentzian.orthogonalForm_symm T hodd]
        have hpow : (T.system.X ^ i.val) T.e = (T.system.X ^ j.val) ((T.system.X ^ (i.val - j.val)) T.e) := by
          rw [← LinearEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hji.le]
        rw [hpow, HGM.Lorentzian.orthogonalForm_X_pow]
      rw [h1, hq_val (i.val - j.val) (by omega)]
      congr 2; exact Fin.ext (by dsimp only; omega)
  have hX_b : ∀ j : Fin n, T.system.X (b j).val =
      ∑ i : Fin n, ((orbXMat delta_vec i j : ℤ) : ℝ) • (b i).val := by
    intro j
    by_cases hj : j.val + 1 < n
    · simp only [orbXMat, Matrix.of_apply, if_pos hj, Int.cast_ite, Int.cast_one, Int.cast_zero,
        ite_smul, one_smul, zero_smul]
      rw [Finset.sum_eq_single (⟨j.val + 1, hj⟩ : Fin n)]
      · simp [b, pow_succ', LinearEquiv.mul_apply]
      · intro i _ hne
        have : i.val ≠ j.val + 1 := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hj_eq : j.val = n - 1 := by omega
      have hXd : T.system.X (b j).val = (T.system.X ^ n) T.e := by
        change T.system.X ((T.system.X ^ j.val) T.e) = (T.system.X ^ n) T.e
        rw [← LinearEquiv.mul_apply, ← pow_succ', hj_eq, Nat.sub_add_cancel (by omega)]
      rw [hXd]
      have hann := congrArg (fun f : T.ModelSpace →ₗ[ℝ] T.ModelSpace => f T.e)
        (HGM.Lorentzian.aeval_delta_X_eq_zero T)
      dsimp only at hann
      rw [← hΔ, polyOfVec, Polynomial.map_sum, map_sum, LinearMap.sum_apply, LinearMap.zero_apply] at hann
      have hterm : ∀ i : Fin (n + 1),
          (Polynomial.aeval T.system.X.toLinearMap
            ((C (delta_vec i) * X ^ i.val).map (Int.castRingHom ℝ))) T.e =
          (delta_vec i : ℝ) • ((T.system.X ^ i.val) T.e) := fun i => by
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
          Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
          HGM.Lorentzian.linearEquiv_toLinearMap_pow_apply, Int.coe_castRingHom]
      simp_rw [hterm] at hann
      rw [Fin.sum_univ_castSucc] at hann
      have hlast : delta_vec (Fin.last n) = -1 := hdn
      simp only [Fin.val_last, hlast, Int.cast_neg, Int.cast_one, neg_one_smul] at hann
      have hsol : (T.system.X ^ n) T.e =
          ∑ i : Fin n, (delta_vec ⟨i.val, by omega⟩ : ℝ) • ((T.system.X ^ i.val) T.e) := by
        have h1 : (∑ i : Fin n, (delta_vec ⟨i.val, by omega⟩ : ℝ) • ((T.system.X ^ i.val) T.e)) +
            -((T.system.X ^ n) T.e) = 0 := hann
        exact (add_neg_eq_zero.mp h1).symm
      rw [hsol]
      apply Finset.sum_congr rfl; intro i _
      simp [orbXMat, if_neg hj, b]
  have hU_b : ∀ j : Fin n, T.system.U (b j).val =
      ∑ i : Fin n, ((orbUMat q_vec i j : ℤ) : ℝ) • (b i).val := by
    intro j
    have hUapp : T.system.U (b j).val = (b j).val - (q_vec j : ℝ) • (b ⟨0, by omega⟩).val := by
      have h1 := T.system.U_apply (b j).val
      have hφ : T.system.φ (b j).val = -T.system.μ (b j).val := rfl
      have hmu : T.system.μ (b j).val = T.orthogonalForm T.e (b j).val :=
        (T.orthogonalForm_e_left (b j).val).symm
      rw [h1, hφ, hmu, T.system_e, neg_smul, ← sub_eq_add_neg]
      have hq : T.orthogonalForm T.e (b j).val = (q_vec j : ℝ) := hq_val j.val j.isLt
      rw [hq]; rfl
    rw [hUapp]
    simp only [orbUMat, Matrix.of_apply, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
      sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    congr 1
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
    · simp
    · intro i _ hne
      have : i.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let B_Q : Matrix (Fin n) (Fin n) ℚ := ((B_den : ℚ)⁻¹) • B_col.map (Int.castRingHom ℚ)
  let Φ_inv : (Fin n → ℚ) →ₗ[ℚ] T.rationalStates :=
    { toFun := fun x => ∑ i : Fin n, (B_Q.mulVec x i) • b i
      map_add' := fun x y => by
        simp only [Matrix.mulVec_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.smul_sum, smul_smul] }
  let qScale : ℚ := (scale_num : ℚ) / (scale_den : ℚ)
  have hqScale_ne : qScale ≠ 0 := by
    dsimp only [qScale]
    exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  let Q_Q : LinearMap.BilinForm ℚ (Fin n → ℚ) := qScale • matBilin ℚ G
  have hG_mat_Q : B_Q.transpose * (orbGramMat q_vec).map (Int.castRingHom ℚ) * B_Q =
      qScale • G.map (Int.castRingHom ℚ) := by
    have hB_denQ : (B_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsdQ : (scale_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hZ : (scale_den : ℤ) • (B_col.transpose * orbGramMat q_vec * B_col) =
        ((scale_num * B_den * B_den : ℕ) : ℤ) • G := by
      ext i j
      have h := hG_eq i j
      simpa only [intMatMul_eq_mul, Matrix.smul_apply, smul_eq_mul] using h
    ext i j
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => ((M i j : ℤ) : ℚ)) hZ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at h1
    simp only [B_Q, qScale, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.map_apply, eq_intCast, smul_eq_mul]
    have hfactor :
        (∑ x : Fin n, (∑ k : Fin n, (B_den : ℚ)⁻¹ * (B_col k i : ℚ) * (orbGramMat q_vec k x : ℚ)) *
          ((B_den : ℚ)⁻¹ * (B_col x j : ℚ))) =
        ((B_den : ℚ)⁻¹ * (B_den : ℚ)⁻¹) *
          (∑ x : Fin n, (∑ k : Fin n, (B_col k i : ℚ) * (orbGramMat q_vec k x : ℚ)) * (B_col x j : ℚ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hfactor]
    have hsum_eq : (∑ x : Fin n,
        (∑ k : Fin n, (B_col k i : ℚ) * (orbGramMat q_vec k x : ℚ)) * (B_col x j : ℚ)) =
        ((scale_num : ℚ) * (B_den : ℚ) * (B_den : ℚ) * (G i j : ℚ)) / (scale_den : ℚ) := by
      rw [eq_div_iff hsdQ]; linarith
    rw [hsum_eq]
    field_simp [hB_denQ, hsdQ]
  have hΦ_inv_isom : ∀ x y : Fin n → ℚ,
      T.integralOrthogonalForm P Q hP hQ (Φ_inv x) (Φ_inv y) = Q_Q x y := by
    intro x y
    simp only [Φ_inv, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, hGram_b]
    have h1 : (∑ j : Fin n, B_Q.mulVec y j * ∑ i : Fin n, B_Q.mulVec x i * (orbGramMat q_vec i j : ℚ)) =
        (B_Q.mulVec x) ⬝ᵥ ((orbGramMat q_vec).map (Int.castRingHom ℚ)).mulVec (B_Q.mulVec y) := by
      generalize B_Q.mulVec x = vx
      generalize B_Q.mulVec y = vy
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, eq_intCast, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [h1]
    calc (B_Q.mulVec x) ⬝ᵥ ((orbGramMat q_vec).map (Int.castRingHom ℚ)).mulVec (B_Q.mulVec y)
        = (Matrix.vecMul x B_Q.transpose) ⬝ᵥ
            (((orbGramMat q_vec).map (Int.castRingHom ℚ) * B_Q).mulVec y) := by
          rw [← Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ ((B_Q.transpose * (orbGramMat q_vec).map (Int.castRingHom ℚ) * B_Q).mulVec y) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.mul_assoc]
      _ = x ⬝ᵥ ((qScale • G.map (Int.castRingHom ℚ)).mulVec y) := by rw [hG_mat_Q]
      _ = Q_Q x y := by
          simp only [Q_Q, LinearMap.smul_apply, smul_eq_mul, matBilin, Matrix.toBilin'_apply',
            Matrix.smul_mulVec, dotProduct_smul]
  have hΦ_inv_inj : Function.Injective Φ_inv := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply hG_nd.1 x; intro y
    have h0 := hΦ_inv_isom x y
    rw [hx, map_zero, LinearMap.zero_apply] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hqScale_ne
  have hΦ_inv_top : LinearMap.range Φ_inv = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hΦ_inv_inj, Module.finrank_pi, Fintype.card_fin,
      T.rationalStates_finrank Qq hQq, hd]
  let Φ : T.rationalStates ≃ₗ[ℚ] (Fin n → ℚ) :=
    ((LinearEquiv.ofInjective Φ_inv hΦ_inv_inj).trans (LinearEquiv.ofTop _ hΦ_inv_top)).symm
  have hΦ_symm : ∀ x : Fin n → ℚ, Φ.symm x = Φ_inv x := fun _ => rfl
  have hΦ_isom : ∀ u v : T.rationalStates,
      Q_Q (Φ u) (Φ v) = T.integralOrthogonalForm P Q hP hQ u v := fun u v => by
    have := hΦ_inv_isom (Φ u) (Φ v)
    rw [← hΦ_symm, ← hΦ_symm, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at this
    exact this.symm
  have hX_mat_Q : (orbXMat delta_vec).map (Int.castRingHom ℚ) * B_Q =
      B_Q * X_mat.map (Int.castRingHom ℚ) := by
    have hZ : orbXMat delta_vec * B_col = B_col * X_mat := by
      ext i j; have h := hX_eq i j; rwa [intMatMul_eq_mul, intMatMul_eq_mul] at h
    have hQ1 : (orbXMat delta_vec).map (Int.castRingHom ℚ) * B_col.map (Int.castRingHom ℚ) =
        B_col.map (Int.castRingHom ℚ) * X_mat.map (Int.castRingHom ℚ) := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hZ]
    simp only [B_Q, Matrix.mul_smul, Matrix.smul_mul, hQ1]
  have hU_mat_Q : (orbUMat q_vec).map (Int.castRingHom ℚ) * B_Q =
      B_Q * U_mat.map (Int.castRingHom ℚ) := by
    have hZ : orbUMat q_vec * B_col = B_col * U_mat := by
      ext i j; have h := hU_eq i j; rwa [intMatMul_eq_mul, intMatMul_eq_mul] at h
    have hQ1 : (orbUMat q_vec).map (Int.castRingHom ℚ) * B_col.map (Int.castRingHom ℚ) =
        B_col.map (Int.castRingHom ℚ) * U_mat.map (Int.castRingHom ℚ) := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hZ]
    simp only [B_Q, Matrix.mul_smul, Matrix.smul_mul, hQ1]
  have hΦ_val : ∀ y : Fin n → ℚ, (Φ_inv y : T.ModelSpace) =
      ∑ i : Fin n, (B_Q.mulVec y i : ℝ) • (b i).val := fun y => by
    change (↑(∑ i : Fin n, B_Q.mulVec y i • b i) : T.ModelSpace) = _
    rw [Submodule.coe_sum]; rfl
  have hU_intertwine : ∀ x : Fin n → ℚ,
      (T.rationalModelHom Pq Qq hPq hQq ⟨T.system.U, hU_mem⟩) (Φ_inv x) =
        Φ_inv (U_elem.val x) := by
    intro x; apply Subtype.ext
    have hLHS : (((T.rationalModelHom Pq Qq hPq hQq ⟨T.system.U, hU_mem⟩) (Φ_inv x)) : T.ModelSpace) =
        T.system.U (Φ_inv x : T.ModelSpace) := rfl
    rw [hLHS, hΦ_val, hΦ_val, map_sum]
    simp_rw [map_smul, hU_b, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_smul]; congr 1
    rw [hU_app x, Matrix.mulVec_mulVec, ← hU_mat_Q, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_intCast]
    apply Finset.sum_congr rfl; intro j _; ring
  have hB_intertwine : ∀ x : Fin n → ℚ,
      (T.rationalModelHom Pq Qq hPq hQq ⟨T.system.B, hB_mem⟩) (Φ_inv x) =
        Φ_inv ((negIntOrth G * X_elem).val x) := by
    intro x; apply Subtype.ext
    have hLHS : (((T.rationalModelHom Pq Qq hPq hQq ⟨T.system.B, hB_mem⟩) (Φ_inv x)) : T.ModelSpace) =
        T.system.B (Φ_inv x : T.ModelSpace) := rfl
    have hnegX : (negIntOrth G * X_elem).val x = -(X_elem.val x) := rfl
    rw [hLHS, hnegX, hΦ_val, hΦ_val, HGM.RankOneSystem.B_apply, map_sum, ← Finset.sum_neg_distrib]
    simp_rw [map_smul, hX_b, Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib, ← neg_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_smul]; congr 1
    rw [hX_app x, Matrix.mulVec_neg, Pi.neg_apply, Rat.cast_neg, Matrix.mulVec_mulVec,
      ← hX_mat_Q, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_intCast, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  have hgrp_scale : HGM.integralFormGroup Q_Q (stdIntLattice n) = IntOrthGroup G := by
    ext g
    change ((∀ u v, qScale * matBilin ℚ G (g u) (g v) =
        qScale * matBilin ℚ G u v) ∧ _) ↔
      ((∀ u v, matBilin ℚ G (g u) (g v) = matBilin ℚ G u v) ∧ _)
    simp only [mul_eq_mul_left_iff, hqScale_ne, or_false]
  let E := HGM.linearAutConj Φ
  have hE_U : E (T.rationalModelHom Pq Qq hPq hQq ⟨T.system.U, hU_mem⟩) = U_elem.val := by
    apply LinearEquiv.ext; intro x
    change Φ ((T.rationalModelHom Pq Qq hPq hQq ⟨T.system.U, hU_mem⟩) (Φ_inv x)) = U_elem.val x
    rw [hU_intertwine, ← hΦ_symm, LinearEquiv.apply_symm_apply]
  have hE_B : E (T.rationalModelHom Pq Qq hPq hQq ⟨T.system.B, hB_mem⟩) =
      (negIntOrth G * X_elem).val := by
    apply LinearEquiv.ext; intro x
    change Φ ((T.rationalModelHom Pq Qq hPq hQq ⟨T.system.B, hB_mem⟩) (Φ_inv x)) = _
    rw [hB_intertwine, ← hΦ_symm, LinearEquiv.apply_symm_apply]
  have hE_A : E (T.rationalModelHom Pq Qq hPq hQq ⟨T.system.A, hA_mem⟩) =
      (U_elem * (negIntOrth G * X_elem)).val := by
    have hAeq : (⟨T.system.A, hA_mem⟩ : T.modelGeneratedGroup) =
        ⟨T.system.U, hU_mem⟩ * ⟨T.system.B, hB_mem⟩ :=
      Subtype.ext (HGM.PingPong.A_eq_U_mul_B T.system)
    rw [hAeq, map_mul, map_mul, hE_U, hE_B]; rfl
  let Γ_cert : Subgroup (IntOrthGroup G) :=
    Subgroup.closure ({U_elem, negIntOrth G * X_elem} : Set (IntOrthGroup G))
  have hstab_cert : ∀ g : T.modelGeneratedGroup,
      ∃ h : IntOrthGroup G, h ∈ Γ_cert ∧ E (T.rationalModelHom Pq Qq hPq hQq g) = h.val := by
    rintro ⟨g, hg⟩
    induction hg using Subgroup.closure_induction with
    | mem f hf =>
      rcases Set.mem_insert_iff.mp hf with rfl | hf
      · exact ⟨U_elem * (negIntOrth G * X_elem),
          Γ_cert.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)), hE_A⟩
      · rcases Set.mem_singleton_iff.mp hf with rfl
        exact ⟨negIntOrth G * X_elem, Subgroup.subset_closure (by simp), hE_B⟩
    | one =>
      exact ⟨1, Γ_cert.one_mem, by change E (T.rationalModelHom Pq Qq hPq hQq 1) = 1; simp⟩
    | mul a b ha hb iha ihb =>
      obtain ⟨h₁, hh₁, heq₁⟩ := iha; obtain ⟨h₂, hh₂, heq₂⟩ := ihb
      refine ⟨h₁ * h₂, Γ_cert.mul_mem hh₁ hh₂, ?_⟩
      change E (T.rationalModelHom Pq Qq hPq hQq (⟨a, ha⟩ * ⟨b, hb⟩)) = (h₁ * h₂).val
      rw [map_mul, map_mul, heq₁, heq₂]; rfl
    | inv a ha iha =>
      obtain ⟨h₁, hh₁, heq₁⟩ := iha
      refine ⟨h₁⁻¹, Γ_cert.inv_mem hh₁, ?_⟩
      change E (T.rationalModelHom Pq Qq hPq hQq (⟨a, ha⟩⁻¹)) = (h₁⁻¹).val
      rw [map_inv, map_inv, heq₁]; rfl
  have hstab : ∀ g : T.modelGeneratedGroup,
      E (T.rationalModelHom Pq Qq hPq hQq g) ∈ HGM.integralFormGroup Q_Q (stdIntLattice n) := by
    intro g; rw [hgrp_scale]
    obtain ⟨h, _, heq⟩ := hstab_cert g; rw [heq]; exact h.property
  let eScale : ↥(HGM.integralFormGroup Q_Q (stdIntLattice n)) ≃* ↥(IntOrthGroup G) :=
    { toFun := fun g => ⟨g.val, (SetLike.ext_iff.mp hgrp_scale g.val).mp g.property⟩
      invFun := fun g => ⟨g.val, (SetLike.ext_iff.mp hgrp_scale g.val).mpr g.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
  let φ : T.modelGeneratedGroup →* ↥(HGM.integralFormGroup Q_Q (stdIntLattice n)) :=
    { toFun := fun g => ⟨E (T.rationalModelHom Pq Qq hPq hQq g), hstab g⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ => Subtype.ext (by simp) }
  have hrange_le : φ.range.map eScale.toMonoidHom ≤ Γ_cert := by
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    obtain ⟨h, hh, heq⟩ := hstab_cert g
    have : eScale.toMonoidHom (φ g) = h := Subtype.ext heq
    rwa [this]
  have hΓ_idx : Γ_cert.index = 0 := index_closure_neg_right_eq_zero hidx
  have hφ_idx : φ.range.index = 0 := by
    rw [← Subgroup.index_map_equiv φ.range eScale]
    have hmul := Subgroup.relIndex_mul_index hrange_le
    rw [hΓ_idx, mul_zero] at hmul; exact hmul.symm
  have hlat_eq : stdIntLattice n = HGM.integerCoordinateLattice (Fin n) := rfl
  exact HGM.Lorentzian.thin_of_rational_isometry_index_eq_zero T P Q hP hQ hdense Q_Q Φ hΦ_isom
    (stdIntLattice n) (hlat_eq ▸ HGM.integerCoordinateLattice_fg (Fin n))
    (hlat_eq ▸ HGM.integerCoordinateLattice_span (Fin n)) hstab hφ_idx

/-- Variant of `thin_of_intOrth_index_eq_zero` taking `⟨J, X⟩.index = 0` where `J = -U`
(as used in Lemmas 6.1, 6.6, and 6.9). -/
theorem thin_of_intOrth_JX_index_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (T : HGM.Triple) (hodd : Odd T.d) (hd : T.d = n)
    (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hdense : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ)
    (G : Matrix (Fin n) (Fin n) ℤ) (hG_nd : (matBilin ℚ G).Nondegenerate)
    (X_mat J_mat : Matrix (Fin n) (Fin n) ℤ)
    (X_elem J_elem : IntOrthGroup G)
    (hX_app : ∀ x : Fin n → ℚ, X_elem.val x = (X_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hJ_app : ∀ x : Fin n → ℚ, J_elem.val x = (J_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hidxJ : (Subgroup.closure ({J_elem, X_elem} : Set (IntOrthGroup G))).index = 0)
    (B_den scale_num scale_den : ℕ) (hB_den : 0 < B_den)
    (hscale_num : 0 < scale_num) (hscale_den : 0 < scale_den)
    (B_col : Matrix (Fin n) (Fin n) ℤ)
    (delta_vec negF_vec : Fin (n + 1) → ℤ)
    (q_vec : Fin n → ℤ)
    (hΔ : (polyOfVec delta_vec).map (Int.castRingHom ℝ) = T.delta)
    (hN : (polyOfVec negF_vec).map (Int.castRingHom ℝ) = -(T.f.comp (-X)))
    (hd0 : delta_vec ⟨0, by omega⟩ = 1)
    (hdn : delta_vec ⟨n, by omega⟩ = -1)
    (hrec : ∀ k : Fin n,
      (∑ j : Fin (k.val + 1), delta_vec ⟨j.val, by omega⟩ * q_vec ⟨k.val - j.val, by omega⟩) =
        delta_vec ⟨k.val, by omega⟩ + negF_vec ⟨k.val, by omega⟩)
    (hG_eq : ∀ i j : Fin n,
      (scale_den : ℤ) * intMatMul (intMatMul B_col.transpose (orbGramMat q_vec)) B_col i j =
        ((scale_num * B_den * B_den : ℕ) : ℤ) * G i j)
    (hX_eq : ∀ i j : Fin n,
      intMatMul (orbXMat delta_vec) B_col i j = intMatMul B_col X_mat i j)
    (hJ_eq : ∀ i j : Fin n,
      intMatMul (orbUMat q_vec) B_col i j = -(intMatMul B_col J_mat i j)) :
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  let U_elem : IntOrthGroup G := negIntOrth G * J_elem
  have hU_app : ∀ x : Fin n → ℚ, U_elem.val x = ((-J_mat).map (Int.castRingHom ℚ)).mulVec x := by
    intro x
    change -(J_elem.val x) = _
    have hneg : (-J_mat).map (Int.castRingHom ℚ) = -(J_mat.map (Int.castRingHom ℚ)) := by
      ext i j; simp
    rw [hJ_app x, hneg, Matrix.neg_mulVec]
  have hU_eq : ∀ i j : Fin n,
      intMatMul (orbUMat q_vec) B_col i j = intMatMul B_col (-J_mat) i j := by
    intro i j
    rw [intMatMul_eq_mul, intMatMul_eq_mul, Matrix.mul_neg, Matrix.neg_apply, ← intMatMul_eq_mul,
      ← intMatMul_eq_mul]
    exact hJ_eq i j
  have hidxU : (Subgroup.closure ({U_elem, X_elem} : Set (IntOrthGroup G))).index = 0 := by
    apply index_closure_neg_left_eq_zero
    have hJU : negIntOrth G * U_elem = J_elem := by
      dsimp only [U_elem]; rw [← mul_assoc, negIntOrth_sq, one_mul]
    rw [hJU]; exact hidxJ
  exact thin_of_intOrth_index_eq_zero hn T hodd hd P Q hP hQ hdense G hG_nd X_mat (-J_mat)
    X_elem U_elem hX_app hU_app hidxU B_den scale_num scale_den hB_den hscale_num hscale_den
    B_col delta_vec negF_vec q_vec hΔ hN hd0 hdn hrec hG_eq hX_eq hU_eq

/-! ### 5. Exact rational Sylvester congruence -> `T.HasLorentzSignature 1` -/

/-- Exact integer Sylvester congruence `Sᵀ (orbGramMat q_vec) S = diag(d)` with `d 0 > 0` and
`d (i + 1) < 0` proves `T.HasLorentzSignature 1` (signature `(1, n - 1)`). -/
theorem hasLorentzSignature_of_sylvester {m : ℕ}
    (T : HGM.Triple) (hodd : Odd T.d) (hd : T.d = m + 1)
    (delta_vec negF_vec : Fin (m + 2) → ℤ) (q_vec : Fin (m + 1) → ℤ)
    (hΔ : (polyOfVec delta_vec).map (Int.castRingHom ℝ) = T.delta)
    (hN : (polyOfVec negF_vec).map (Int.castRingHom ℝ) = -(T.f.comp (-X)))
    (hd0 : delta_vec ⟨0, by omega⟩ = 1)
    (hrec : ∀ k : Fin (m + 1),
      (∑ j : Fin (k.val + 1), delta_vec ⟨j.val, by omega⟩ * q_vec ⟨k.val - j.val, by omega⟩) =
        delta_vec ⟨k.val, by omega⟩ + negF_vec ⟨k.val, by omega⟩)
    (S S_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (c : ℤ) (hc : c ≠ 0)
    (d : Fin (m + 1) → ℤ) (hd_pos : 0 < d 0) (hd_neg : ∀ j : Fin m, d j.succ < 0)
    (hS_inv : ∀ i j : Fin (m + 1), intMatMul S S_inv i j = if i = j then c else 0)
    (hSyl : ∀ i j : Fin (m + 1),
      intMatMul (intMatMul S.transpose (orbGramMat q_vec)) S i j = if i = j then d i else 0) :
    T.HasLorentzSignature 1 := by
  have hq_val := orbit_moments_eq T hodd hd delta_vec negF_vec q_vec hΔ hN hd0 hrec
  let eOrb : Module.Basis (Fin (m + 1)) ℝ T.ModelSpace :=
    (HGM.Lorentzian.orbitBasis T).reindex (finCongr hd)
  have heOrb_apply : ∀ i : Fin (m + 1), eOrb i = (T.system.X ^ i.val) T.e := by
    intro i; simp [eOrb, HGM.Lorentzian.orbitBasis]
  have hGramR : ∀ i j : Fin (m + 1),
      T.orthogonalForm (eOrb i) (eOrb j) = (orbGramMat q_vec i j : ℝ) := by
    intro i j; rw [heOrb_apply, heOrb_apply]
    rcases le_or_gt i.val j.val with hij | hji
    · have h1 : T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
          T.orthogonalForm T.e ((T.system.X ^ (j.val - i.val)) T.e) := by
        have hpow : (T.system.X ^ j.val) T.e = (T.system.X ^ i.val) ((T.system.X ^ (j.val - i.val)) T.e) := by
          rw [← LinearEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hij]
        rw [hpow, HGM.Lorentzian.orthogonalForm_X_pow]
      rw [h1, hq_val (j.val - i.val) (by omega)]
      simp only [orbGramMat, Matrix.of_apply]
      congr 2; exact Fin.ext (by dsimp only; omega)
    · have h1 : T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
          T.orthogonalForm T.e ((T.system.X ^ (i.val - j.val)) T.e) := by
        rw [HGM.Lorentzian.orthogonalForm_symm T hodd]
        have hpow : (T.system.X ^ i.val) T.e = (T.system.X ^ j.val) ((T.system.X ^ (i.val - j.val)) T.e) := by
          rw [← LinearEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hji.le]
        rw [hpow, HGM.Lorentzian.orthogonalForm_X_pow]
      rw [h1, hq_val (i.val - j.val) (by omega)]
      simp only [orbGramMat, Matrix.of_apply]
      congr 2; exact Fin.ext (by dsimp only; omega)
  let SR : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := S.map (Int.castRingHom ℝ)
  let SinvR : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := ((c : ℝ)⁻¹) • S_inv.map (Int.castRingHom ℝ)
  let GR : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (orbGramMat q_vec).map (Int.castRingHom ℝ)
  have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hSSinv : SR * SinvR = 1 := by
    have hZ : S * S_inv = c • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) := by
      ext i j; have h := hS_inv i j; rw [intMatMul_eq_mul] at h; simpa [Matrix.one_apply] using h
    have hM : SR * S_inv.map (Int.castRingHom ℝ) = (c : ℝ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
      dsimp only [SR]; rw [← Matrix.map_mul, hZ]
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, eq_intCast]
      split_ifs <;> simp
    dsimp only [SinvR]; rw [Matrix.mul_smul, hM, smul_smul, inv_mul_cancel₀ hcR, one_smul]
  have hSinvS : SinvR * SR = 1 := mul_eq_one_comm.mp hSSinv
  have hSylR : SR.transpose * GR * SR = Matrix.diagonal (fun i => (d i : ℝ)) := by
    have hZ : S.transpose * orbGramMat q_vec * S = Matrix.diagonal d := by
      ext i j; have h := hSyl i j
      rw [intMatMul_eq_mul, intMatMul_eq_mul] at h
      simpa [Matrix.diagonal_apply] using h
    dsimp only [SR, GR]
    rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hZ]
    ext i j; simp [Matrix.diagonal_apply]
  have hG_eq : GR = SinvR.transpose * Matrix.diagonal (fun i => (d i : ℝ)) * SinvR := by
    calc GR = (SinvR.transpose * SR.transpose) * GR * (SR * SinvR) := by
          rw [← Matrix.transpose_mul, hSSinv, Matrix.transpose_one, one_mul, mul_one]
      _ = SinvR.transpose * (SR.transpose * GR * SR) * SinvR := by
          simp only [Matrix.mul_assoc]
      _ = SinvR.transpose * Matrix.diagonal (fun i => (d i : ℝ)) * SinvR := by rw [hSylR]
  -- Define `ι : T.ModelSpace →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin m)` from `SinvR` and `√|d_i|`!
  let coords : T.ModelSpace →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    (Matrix.mulVecLin SinvR).comp eOrb.equivFun.toLinearMap
  let ι : T.ModelSpace →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun v =>
        (Real.sqrt (d 0 : ℝ) * coords v 0,
         (EuclideanSpace.equiv (Fin m) ℝ).symm fun j =>
           Real.sqrt (-(d j.succ : ℝ)) * coords v j.succ)
      map_add' := fun u v => by
        ext
        · simp [map_add, mul_add]
        · simp [map_add, mul_add]
      map_smul' := fun r u => by
        ext
        · simp [map_smul]; ring
        · simp [map_smul]; ring }
  apply HGM.Lorentzian.hasLorentzSignature_of_lorentz_embedding T hodd ι
  intro u v
  have hpair : HGM.Lorentz.pairing (ι u) (ι v) =
      (d 0 : ℝ) * (coords u 0 * coords v 0) +
        ∑ j : Fin m, (d j.succ : ℝ) * (coords u j.succ * coords v j.succ) := by
    simp only [HGM.Lorentz.pairing, ι, LinearMap.coe_mk, AddHom.coe_mk,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    change (Real.sqrt (d 0 : ℝ) * coords u 0) * (Real.sqrt (d 0 : ℝ) * coords v 0) -
        (∑ j : Fin m,
          (Real.sqrt (-(d j.succ : ℝ)) * coords v j.succ) *
            (Real.sqrt (-(d j.succ : ℝ)) * coords u j.succ)) = _
    have hd0_nonneg : (0 : ℝ) ≤ (d 0 : ℝ) := by exact_mod_cast hd_pos.le
    have h0 : (Real.sqrt (d 0 : ℝ) * coords u 0) * (Real.sqrt (d 0 : ℝ) * coords v 0) =
        (d 0 : ℝ) * (coords u 0 * coords v 0) := by
      calc (Real.sqrt (d 0 : ℝ) * coords u 0) * (Real.sqrt (d 0 : ℝ) * coords v 0)
          = (Real.sqrt (d 0 : ℝ) * Real.sqrt (d 0 : ℝ)) * (coords u 0 * coords v 0) := by ring
        _ = (d 0 : ℝ) * (coords u 0 * coords v 0) := by rw [Real.mul_self_sqrt hd0_nonneg]
    have hsum : (∑ j : Fin m,
        (Real.sqrt (-(d j.succ : ℝ)) * coords v j.succ) *
          (Real.sqrt (-(d j.succ : ℝ)) * coords u j.succ)) =
        -(∑ j : Fin m, (d j.succ : ℝ) * (coords u j.succ * coords v j.succ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j _
      have hdj_nonneg : (0 : ℝ) ≤ -(d j.succ : ℝ) := by
        have : (d j.succ : ℝ) < 0 := by exact_mod_cast hd_neg j
        linarith
      calc (Real.sqrt (-(d j.succ : ℝ)) * coords v j.succ) *
              (Real.sqrt (-(d j.succ : ℝ)) * coords u j.succ)
          = (Real.sqrt (-(d j.succ : ℝ)) * Real.sqrt (-(d j.succ : ℝ))) *
              (coords u j.succ * coords v j.succ) := by ring
        _ = (-(d j.succ : ℝ)) * (coords u j.succ * coords v j.succ) := by
            rw [Real.mul_self_sqrt hdj_nonneg]
        _ = -((d j.succ : ℝ) * (coords u j.succ * coords v j.succ)) := by ring
    rw [h0, hsum]; ring
  rw [hpair, ← Fin.sum_univ_succ (f := fun i : Fin (m + 1) => (d i : ℝ) * (coords u i * coords v i))]
  have hQ_repr : T.orthogonalForm u v =
      (eOrb.equivFun u) ⬝ᵥ GR.mulVec (eOrb.equivFun v) := by
    have hu : u = ∑ i : Fin (m + 1), eOrb.equivFun u i • eOrb i := (eOrb.sum_repr u).symm
    have hv : v = ∑ j : Fin (m + 1), eOrb.equivFun v j • eOrb j := (eOrb.sum_repr v).symm
    conv_lhs => rw [hu, hv]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hGramR,
      dotProduct, Matrix.mulVec, GR, Matrix.map_apply, eq_intCast, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hQ_repr, hG_eq]
  have hcalc : (eOrb.equivFun u) ⬝ᵥ
        (SinvR.transpose * Matrix.diagonal (fun i => (d i : ℝ)) * SinvR).mulVec (eOrb.equivFun v) =
      (coords u) ⬝ᵥ (Matrix.diagonal (fun i => (d i : ℝ))).mulVec (coords v) := by
    change (eOrb.equivFun u) ⬝ᵥ _ = (SinvR.mulVec (eOrb.equivFun u)) ⬝ᵥ
        (Matrix.diagonal (fun i => (d i : ℝ))).mulVec (SinvR.mulVec (eOrb.equivFun v))
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hcalc]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl; intro i _; ring

end HGM.Lorentzian.OrbitBridge
