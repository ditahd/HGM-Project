import HGM.Lorentzian.RationalCore.RealizationAndEichler
import HGM.Lorentzian.CuspData.CuspReflection

/-!
# Lemma 10.3 (`lem:cartan-path`): Full-Group Cartan-Path Lemma (Parts (a) and (b))

Formalization of the two-part Lemma 10.3 in the combined manuscript:

- **Part (a) (Cartan path in `L`)**:
  - `IsCartanPath G v`: a path `e = v_0, v_1, …, v_r = X e` of norm-`2` vectors in `L = ℤ^n`
    with `Q(v_{i-1}, v_i) = 3` at every step.
  - `exists_refl_of_cartan_path`: constructs `w = σ_{r_r} ⋯ σ_{r_1} ∈ R_{-2}(L)` sending `e` to `X e`.
  - `cartan_path_finite_quotient`: independently of `[O(L) : R_{-2}(L)]`, the image of
    `⟨X, J⟩` in `O(L) / R_{-2}(L)` (and in `O^+(L) / R_{-2}(L)` when `X, J ∈ O^+(L)`) is **finite**.
  - `cartan_path_index_eq_zero`: when `[O(L) : R_{-2}(L)] = ∞`, `⟨X, J⟩` has infinite index in `O(L)`.
- **Part (b) (Finite-order commuting branch, allowing `e ∉ L`)**:
  - `cartan_finite_order_alt_finite_quotient`: for `X, U ∈ O(L)` with `IsOfFinOrder X`,
    `e ∈ L ⊗ ℝ` of norm `Q(e, e) = 2` (NOT assumed in `L`), `U_ℝ = I - e Q(e, ·)`, and
    `s ∈ R_{-2}(L)` with `s U s⁻¹ = X U X⁻¹`, BOTH `⟨X, U⟩` and `⟨-X, U⟩` have **finite** image
    in `O(L) / R_{-2}(L)` (independently of `[O(L) : R_{-2}(L)]`).
  - `cartan_finite_order_alt_index_eq_zero`: when `[O(L) : R_{-2}(L)] = ∞`, `⟨X, U⟩` (and `⟨-X, U⟩`)
    has infinite index in `O(L)`.
  - `cartan_finite_order_alt_plus`: the signed `O^+(L)` version when `X, J ∈ O^+(L)` with `J = -U`,
    proving finite image in `O^+(L) / R_{-2}(L)` and infinite index when `[O(L) : R_{-2}(L)] = ∞`.
-/

noncomputable section

namespace HGM.Lorentzian.CartanPath

open HGM.Core.HoroballCusp HGM.Lorentzian.CuspReflection HGM.Lorentzian.RationalRealizationAndEichler

variable {n : ℕ}

/-! ### Part (a): Arbitrary-length Cartan paths and finite quotient image -/

/-- A path `v_0, v_1, …, v_r` of norm-`2` vectors in `(ℤ^n, G)` with `G(v_{i-1}, v_i) = 3`
at every step (Lemma 10.3(a)). -/
def IsCartanPath (G : Matrix (Fin n) (Fin n) ℤ) : List (Fin n → ℤ) → Prop
  | [] => False
  | [v] => matBilin ℤ G v v = 2
  | v :: w :: rest =>
      matBilin ℤ G v v = 2 ∧ matBilin ℤ G v w = 3 ∧ IsCartanPath G (w :: rest)

/-- Single Cartan step: if `Q(u, u) = Q(v, v) = 2` and `Q(u, v) = 3`, then `r = u - v` has
norm `-2` and `intRootRefl hG r hr` sends `u` to `v`. -/
theorem cartan_step_refl {G : Matrix (Fin n) (Fin n) ℤ} (hG : G.transpose = G)
    (u v : Fin n → ℤ)
    (hu : matBilin ℤ G u u = 2) (hv : matBilin ℤ G v v = 2) (huv : matBilin ℤ G u v = 3) :
    ∃ (hr : matBilin ℤ G (u - v) (u - v) = -2),
      (intRootRefl hG (u - v) hr).val (castVec ℚ u) = castVec ℚ v := by
  have hQ : (matBilin ℤ G).IsSymm := matBilin_isSymm ℤ hG
  have hr : matBilin ℤ G (u - v) (u - v) = -2 := by
    simp only [map_sub, LinearMap.sub_apply, hu, hv, huv, hQ.eq v u]
    norm_num
  refine ⟨hr, ?_⟩
  have hpair : matBilin ℚ G (castVec ℚ u) (castVec ℚ (u - v)) = -1 := by
    have hZ : matBilin ℤ G u (u - v) = -1 := by
      simp only [map_sub, hu, huv]; norm_num
    have hcast : (matBilin ℤ G u (u - v) : ℚ) = matBilin ℚ G (castVec ℚ u) (castVec ℚ (u - v)) := by
      simp [matBilin_apply, castVec]
    rw [← hcast, hZ]; norm_num
  change castVec ℚ u + matBilin ℚ G (castVec ℚ u) (castVec ℚ (u - v)) • castVec ℚ (u - v) = castVec ℚ v
  rw [hpair, neg_one_smul]
  ext i; simp [castVec]

/-- **Constructive reflection word from an arbitrary Cartan path (Lemma 10.3(a))**:
for any Cartan path `v_0, …, v_r` in `(ℤ^n, G)`, there exists `w ∈ R_{-2}(L)` with `w(v_0) = v_r`. -/
theorem exists_refl_of_cartan_path {G : Matrix (Fin n) (Fin n) ℤ} (hG : G.transpose = G) :
    ∀ (path : List (Fin n → ℤ)), IsCartanPath G path →
      ∀ (a b : Fin n → ℤ), path.head? = some a → path.getLast? = some b →
      ∃ w ∈ reflSubgroup hG, w.val (castVec ℚ a) = castVec ℚ b
  | [], hpath, _, _, _, _ => False.elim hpath
  | [v], _, a, b, ha, hb => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    simp only [List.getLast?_singleton, Option.some.injEq] at hb
    subst ha; subst hb
    exact ⟨1, (reflSubgroup hG).one_mem, rfl⟩
  | v :: w :: rest, hpath, a, b, ha, hb => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rcases hpath with ⟨hv2, hvw3, hrest⟩
    have hw2 : matBilin ℤ G w w = 2 := by
      cases rest with
      | nil => exact hrest
      | cons _ _ => exact hrest.1
    obtain ⟨hr, hstep⟩ := cartan_step_refl hG v w hv2 hw2 hvw3
    have hb' : (w :: rest).getLast? = some b := by
      simpa [List.getLast?_cons_cons] using hb
    obtain ⟨w', hw'R, hw'_eq⟩ :=
      exists_refl_of_cartan_path hG (w :: rest) hrest w b rfl hb'
    refine ⟨w' * intRootRefl hG (v - w) hr,
      (reflSubgroup hG).mul_mem hw'R (Subgroup.subset_closure ⟨v - w, hr, rfl⟩), ?_⟩
    change w'.val ((intRootRefl hG (v - w) hr).val (castVec ℚ v)) = castVec ℚ b
    rw [hstep, hw'_eq]

/-- **Lemma 10.3(a) (Finite quotient image, independent of `[O(L) : R_{-2}(L)]`)**:
if `J ∈ LineStab G e` and `w ∈ R_{-2}(L)` sends `e` to `X e` (in particular, from any Cartan path
from `e` to `X e`), then the image of `⟨X, J⟩` in `O(L) / R_{-2}(L)` is finite. -/
theorem cartan_path_finite_quotient {G : Matrix (Fin n) (Fin n) ℤ}
    (hG : G.transpose = G) (hsig : HasSigOneNeg G)
    (e : Fin n → ℤ) (he_pos : 0 < dotProduct e (G.mulVec e))
    (X J : IntOrthGroup G) (hJ : J ∈ LineStab G e)
    (path : List (Fin n → ℤ)) (hpath : IsCartanPath G path)
    (hstart : path.head? = some e)
    (hend : ∃ xe : Fin n → ℤ, castVec ℚ xe = X.val (castVec ℚ e) ∧ path.getLast? = some xe) :
    haveI : (reflSubgroup hG).Normal := reflSubgroup_normal hG
    Finite ((Subgroup.closure ({X, J} : Set (IntOrthGroup G))).map
      (QuotientGroup.mk' (reflSubgroup hG))) := by
  haveI : (reflSubgroup hG).Normal := reflSubgroup_normal hG
  rcases hend with ⟨xe, hxe_eq, hxe_last⟩
  obtain ⟨w, hwR, hw_eq⟩ := exists_refl_of_cartan_path hG path hpath e xe hstart hxe_last
  rw [hxe_eq] at hw_eq
  let R := reflSubgroup hG
  let S := LineStab G e
  let π := QuotientGroup.mk' R
  have hS_fin : (S : Set (IntOrthGroup G)).Finite := lineStab_finite G hG hsig e he_pos
  have hle : Subgroup.closure ({X, J} : Set (IntOrthGroup G)) ≤ S ⊔ R := by
    rw [Subgroup.closure_le]
    rintro g (hg | hg)
    · rw [hg]
      have hwX : w⁻¹ * X ∈ S := by
        left; change w.val.symm (X.val (castVec ℚ e)) = castVec ℚ e
        rw [← hw_eq, w.val.symm_apply_apply]
      have hX_eq : X = w * (w⁻¹ * X) := by group
      rw [hX_eq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hwR) (Subgroup.mem_sup_left hwX)
    · rw [hg]
      exact Subgroup.mem_sup_left hJ
  have hmap_le : (Subgroup.closure ({X, J} : Set (IntOrthGroup G))).map π ≤ S.map π := by
    calc (Subgroup.closure ({X, J} : Set (IntOrthGroup G))).map π
        ≤ (S ⊔ R).map π := Subgroup.map_mono hle
      _ = S.map π ⊔ R.map π := Subgroup.map_sup _ _ _
      _ = S.map π := by
          have hRbot : R.map π = ⊥ := by
            ext q; simp only [Subgroup.mem_map, Subgroup.mem_bot]
            constructor
            · rintro ⟨r, hr, rfl⟩; exact (QuotientGroup.eq_one_iff r).mpr hr
            · rintro rfl; exact ⟨1, R.one_mem, map_one π⟩
          rw [hRbot, sup_bot_eq]
  have hSmap_fin : ((S.map π : Subgroup (IntOrthGroup G ⧸ R)) : Set (IntOrthGroup G ⧸ R)).Finite := by
    rw [Subgroup.coe_map]
    exact hS_fin.image π
  exact (hSmap_fin.subset hmap_le).to_subtype

/-- Subgroup `R_{-2}(L)` viewed inside any subgroup `Oplus ≤ O(L)` (for example `O^+(L)`). -/
def reflSubgroupPlus {G : Matrix (Fin n) (Fin n) ℤ} (hG : G.transpose = G)
    (Oplus : Subgroup (IntOrthGroup G)) : Subgroup Oplus :=
  (reflSubgroup hG).subgroupOf Oplus

instance reflSubgroupPlus_normal {G : Matrix (Fin n) (Fin n) ℤ} (hG : G.transpose = G)
    (Oplus : Subgroup (IntOrthGroup G)) : (reflSubgroupPlus hG Oplus).Normal := by
  haveI : (reflSubgroup hG).Normal := reflSubgroup_normal hG
  unfold reflSubgroupPlus
  infer_instance

/-- Pulling back finiteness from `O(L) / R_{-2}(L)` to `Oplus / (R_{-2}(L) ∩ Oplus)` via the
injective map `Oplus / (R_{-2}(L) ∩ Oplus) ↪ O(L) / R_{-2}(L)`. -/
theorem finite_quotient_plus_of_amb {G : Matrix (Fin n) (Fin n) ℤ}
    (hG : G.transpose = G) (Oplus : Subgroup (IntOrthGroup G))
    (H : Subgroup Oplus)
    (hfin_amb : haveI : (reflSubgroup hG).Normal := reflSubgroup_normal hG
      Finite ((H.map Oplus.subtype).map (QuotientGroup.mk' (reflSubgroup hG)))) :
    Finite (H.map (QuotientGroup.mk' (reflSubgroupPlus hG Oplus))) := by
  haveI : (reflSubgroup hG).Normal := reflSubgroup_normal hG
  let f : Oplus ⧸ reflSubgroupPlus hG Oplus →* IntOrthGroup G ⧸ reflSubgroup hG :=
    QuotientGroup.map (reflSubgroupPlus hG Oplus) (reflSubgroup hG) Oplus.subtype
      (fun x hx => hx)
  have hf_inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro q hq
    induction q using QuotientGroup.induction_on with
    | H x =>
      change QuotientGroup.mk (x : IntOrthGroup G) = 1 at hq
      rw [QuotientGroup.eq_one_iff] at hq ⊢
      exact hq
  let Qplus := H.map (QuotientGroup.mk' (reflSubgroupPlus hG Oplus))
  let Qamb := (H.map Oplus.subtype).map (QuotientGroup.mk' (reflSubgroup hG))
  have hmaps : ∀ q ∈ Qplus, f q ∈ Qamb := by
    rintro q ⟨y, hy, rfl⟩
    exact ⟨y.val, ⟨y, hy, rfl⟩, rfl⟩
  have hQ_fin : (Qplus : Set (Oplus ⧸ reflSubgroupPlus hG Oplus)).Finite := by
    haveI : Finite Qamb := hfin_amb
    have hfin_set : (Qamb : Set (IntOrthGroup G ⧸ reflSubgroup hG)).Finite :=
      Set.toFinite (Qamb : Set (IntOrthGroup G ⧸ reflSubgroup hG))
    exact (hfin_set.preimage hf_inj.injOn).subset hmaps
  exact hQ_fin.to_subtype

/-- **Lemma 10.3(a) (`O^+(L)` quotient version)**:
If `X, J ∈ Oplus` where `Oplus ≤ O(L)` (such as `O^+(L)` containing `R_{-2}(L)`), then the image
of `⟨X, J⟩` in `Oplus / (R_{-2}(L) ∩ Oplus)` is finite. -/
theorem cartan_path_finite_quotient_plus {G : Matrix (Fin n) (Fin n) ℤ}
    (hG : G.transpose = G) (hsig : HasSigOneNeg G)
    (Oplus : Subgroup (IntOrthGroup G))
    (e : Fin n → ℤ) (he_pos : 0 < dotProduct e (G.mulVec e))
    (X J : IntOrthGroup G) (hJ : J ∈ LineStab G e)
    (hX_plus : X ∈ Oplus) (hJ_plus : J ∈ Oplus)
    (path : List (Fin n → ℤ)) (hpath : IsCartanPath G path)
    (hstart : path.head? = some e)
    (hend : ∃ xe : Fin n → ℤ, castVec ℚ xe = X.val (castVec ℚ e) ∧ path.getLast? = some xe) :
    Finite ((Subgroup.closure ({⟨X, hX_plus⟩, ⟨J, hJ_plus⟩} : Set Oplus)).map
      (QuotientGroup.mk' (reflSubgroupPlus hG Oplus))) := by
  haveI : (reflSubgroup hG).Normal := reflSubgroup_normal hG
  apply finite_quotient_plus_of_amb hG Oplus
  have hmap : (Subgroup.closure ({⟨X, hX_plus⟩, ⟨J, hJ_plus⟩} : Set Oplus)).map Oplus.subtype =
      Subgroup.closure ({X, J} : Set (IntOrthGroup G)) := by
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton]; rfl
  rw [hmap]
  exact cartan_path_finite_quotient hG hsig e he_pos X J hJ path hpath hstart hend

/-- **Lemma 10.3(a) (Infinite index deduction from arbitrary Cartan path)**. -/
theorem cartan_path_index_eq_zero {G : Matrix (Fin n) (Fin n) ℤ}
    (hG : G.transpose = G) (hsig : HasSigOneNeg G)
    (e : Fin n → ℤ) (he_pos : 0 < dotProduct e (G.mulVec e))
    (X J : IntOrthGroup G) (hJ : J ∈ LineStab G e)
    (path : List (Fin n → ℤ)) (hpath : IsCartanPath G path)
    (hstart : path.head? = some e)
    (hend : ∃ xe : Fin n → ℤ, castVec ℚ xe = X.val (castVec ℚ e) ∧ path.getLast? = some xe)
    (hR_inf : (reflSubgroup hG).index = 0) :
    (Subgroup.closure ({X, J} : Set (IntOrthGroup G))).index = 0 := by
  haveI : (reflSubgroup hG).Normal := reflSubgroup_normal hG
  exact subgroup_index_eq_zero_of_finite_quotient (reflSubgroup hG) hR_inf _
    (cartan_path_finite_quotient hG hsig e he_pos X J hJ path hpath hstart hend)

/-! ### Part (b): Commuting finite-order branch (allowing `e ∈ L ⊗ ℝ`, `e ∉ L`) -/

/-- Pure group-theoretic finite-image lemma: two commuting finite-order images modulo `N`
generate a finite image in `G ⧸ N` (independently of `N.index`). -/
theorem finite_quotient_of_commuting_finOrder {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (u x : G)
    (hu : IsOfFinOrder (QuotientGroup.mk' N u))
    (hx : IsOfFinOrder (QuotientGroup.mk' N x))
    (hcomm : Commute (QuotientGroup.mk' N u) (QuotientGroup.mk' N x)) :
    Finite ((Subgroup.closure ({u, x} : Set G)).map (QuotientGroup.mk' N)) := by
  classical
  let π := QuotientGroup.mk' N
  let Q := (Subgroup.closure ({u, x} : Set G)).map π
  have hQ_eq : Q = Subgroup.closure ({π u, π x} : Set (G ⧸ N)) := by
    dsimp [Q]; rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton]
  have hsub : ∀ z ∈ Q, ∃ a < orderOf (π u), ∃ b < orderOf (π x), z = (π u) ^ a * (π x) ^ b := by
    intro z hz
    rw [hQ_eq] at hz
    induction hz using Subgroup.closure_induction with
    | mem w hw =>
      rcases hw with rfl | rfl
      · by_cases hou : orderOf (π u) = 1
        · exact ⟨0, orderOf_pos_iff.mpr hu, 0, orderOf_pos_iff.mpr hx, by
            simp [orderOf_eq_one_iff.mp hou]⟩
        · exact ⟨1, lt_of_le_of_ne (Nat.succ_le_of_lt (orderOf_pos_iff.mpr hu)) (Ne.symm hou),
            0, orderOf_pos_iff.mpr hx, by simp⟩
      · by_cases hox : orderOf (π x) = 1
        · exact ⟨0, orderOf_pos_iff.mpr hu, 0, orderOf_pos_iff.mpr hx, by
            simp [orderOf_eq_one_iff.mp hox]⟩
        · exact ⟨0, orderOf_pos_iff.mpr hu,
            1, lt_of_le_of_ne (Nat.succ_le_of_lt (orderOf_pos_iff.mpr hx)) (Ne.symm hox), by simp⟩
    | one => exact ⟨0, orderOf_pos_iff.mpr hu, 0, orderOf_pos_iff.mpr hx, by simp⟩
    | mul w₁ w₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨a₁, _, b₁, _, rfl⟩
      rcases ih₂ with ⟨a₂, _, b₂, _, rfl⟩
      let m := orderOf (π u)
      let k := orderOf (π x)
      refine ⟨(a₁ + a₂) % m, Nat.mod_lt _ (orderOf_pos_iff.mpr hu),
        (b₁ + b₂) % k, Nat.mod_lt _ (orderOf_pos_iff.mpr hx), ?_⟩
      have hcomm1 : (π x) ^ b₁ * (π u) ^ a₂ = (π u) ^ a₂ * (π x) ^ b₁ :=
        (hcomm.pow_pow a₂ b₁).eq.symm
      have hpu : (π u) ^ (a₁ + a₂) = (π u) ^ ((a₁ + a₂) % m) := by
        conv_lhs => rw [← Nat.div_add_mod (a₁ + a₂) m, pow_add, pow_mul, pow_orderOf_eq_one,
          one_pow, one_mul]
      have hpx : (π x) ^ (b₁ + b₂) = (π x) ^ ((b₁ + b₂) % k) := by
        conv_lhs => rw [← Nat.div_add_mod (b₁ + b₂) k, pow_add, pow_mul, pow_orderOf_eq_one,
          one_pow, one_mul]
      calc ((π u) ^ a₁ * (π x) ^ b₁) * ((π u) ^ a₂ * (π x) ^ b₂)
          = (π u) ^ a₁ * ((π x) ^ b₁ * (π u) ^ a₂) * (π x) ^ b₂ := by group
        _ = (π u) ^ a₁ * ((π u) ^ a₂ * (π x) ^ b₁) * (π x) ^ b₂ := by rw [hcomm1]
        _ = (π u) ^ (a₁ + a₂) * (π x) ^ (b₁ + b₂) := by rw [pow_add, pow_add]; group
        _ = (π u) ^ ((a₁ + a₂) % m) * (π x) ^ ((b₁ + b₂) % k) := by rw [hpu, hpx]
    | inv w _ ih =>
      rcases ih with ⟨a, ha, b, hb, rfl⟩
      let m := orderOf (π u)
      let k := orderOf (π x)
      refine ⟨(m - a) % m, Nat.mod_lt _ (orderOf_pos_iff.mpr hu),
        (k - b) % k, Nat.mod_lt _ (orderOf_pos_iff.mpr hx), ?_⟩
      have hprod : ((π u) ^ a * (π x) ^ b) * ((π u) ^ ((m - a) % m) * (π x) ^ ((k - b) % k)) = 1 := by
        have hcu : (π x) ^ b * (π u) ^ ((m - a) % m) = (π u) ^ ((m - a) % m) * (π x) ^ b :=
          (hcomm.pow_pow _ b).eq.symm
        have hpu : (π u) ^ (a + (m - a) % m) = 1 := by
          by_cases ha0 : a = 0
          · subst ha0; simp [m]
          · rw [Nat.mod_eq_of_lt (Nat.sub_lt (orderOf_pos_iff.mpr hu) (Nat.pos_of_ne_zero ha0)),
              Nat.add_sub_of_le ha.le, pow_orderOf_eq_one]
        have hpx : (π x) ^ (b + (k - b) % k) = 1 := by
          by_cases hb0 : b = 0
          · subst hb0; simp [k]
          · rw [Nat.mod_eq_of_lt (Nat.sub_lt (orderOf_pos_iff.mpr hx) (Nat.pos_of_ne_zero hb0)),
              Nat.add_sub_of_le hb.le, pow_orderOf_eq_one]
        calc ((π u) ^ a * (π x) ^ b) * ((π u) ^ ((m - a) % m) * (π x) ^ ((k - b) % k))
            = (π u) ^ a * ((π x) ^ b * (π u) ^ ((m - a) % m)) * (π x) ^ ((k - b) % k) := by group
          _ = (π u) ^ a * ((π u) ^ ((m - a) % m) * (π x) ^ b) * (π x) ^ ((k - b) % k) := by rw [hcu]
          _ = (π u) ^ (a + (m - a) % m) * (π x) ^ (b + (k - b) % k) := by rw [pow_add, pow_add]; group
          _ = 1 := by rw [hpu, hpx, mul_one]
      exact (eq_inv_of_mul_eq_one_right hprod).symm
  let F : Finset (G ⧸ N) :=
    (Finset.range (orderOf (π u)) ×ˢ Finset.range (orderOf (π x))).image
      (fun ab => (π u) ^ ab.1 * (π x) ^ ab.2)
  have hQ_sub : (Q : Set (G ⧸ N)) ⊆ (F : Set (G ⧸ N)) := by
    intro z hz
    rcases hsub z hz with ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩, rfl⟩)
  exact (F.finite_toSet.subset hQ_sub).to_subtype

/-- An element `U ∈ O(L)` acting on `L ⊗ ℝ` as `I - e Q(e, ·)` with `Q(e, e) = 2` satisfies `U² = 1`. -/
theorem sq_eq_one_of_real_reflection {G : Matrix (Fin n) (Fin n) ℤ}
    (U : IntOrthGroup G) (e : Fin n → ℝ) (he2 : matBilin ℝ G e e = 2)
    (hU : ∀ x : Fin n → ℚ, (fun i => ((U.val x) i : ℝ)) =
      (fun i => (x i : ℝ)) - matBilin ℝ G e (fun i => (x i : ℝ)) • e) :
    U ^ 2 = 1 := by
  apply Subtype.ext; apply LinearEquiv.ext; intro x
  ext i
  apply Rat.cast_injective (α := ℝ)
  have h1 := hU (U.val x)
  have h2 := hU x
  change (fun j => ((U.val (U.val x)) j : ℝ)) i = (x i : ℝ)
  rw [h1, h2]
  simp only [map_sub, map_smul, smul_eq_mul, he2, Pi.sub_apply, Pi.smul_apply]
  ring

private lemma isOfFinOrder_map {G H : Type*} [Group G] [Group H]
    (f : G →* H) {x : G} (hx : IsOfFinOrder x) : IsOfFinOrder (f x) := by
  rw [isOfFinOrder_iff_pow_eq_one] at hx ⊢
  obtain ⟨k, hk, hxk⟩ := hx
  exact ⟨k, hk, by rw [← map_pow, hxk, map_one]⟩

/-- Central negation `-I` as an element of `IntOrthGroup G`. -/
def negIntOrth (G : Matrix (Fin n) (Fin n) ℤ) : IntOrthGroup G :=
  ⟨LinearEquiv.neg ℚ,
    fun x y => by simp,
    fun x => by
      constructor
      · intro hx i; rcases hx i with ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        simp only [LinearEquiv.neg_apply, Pi.neg_apply] at hk ⊢
        push_cast; linarith
      · intro hx i; rcases hx i with ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        simp only [LinearEquiv.neg_apply, Pi.neg_apply] at hk ⊢
        push_cast; linarith⟩

theorem negIntOrth_sq (G : Matrix (Fin n) (Fin n) ℤ) : negIntOrth G ^ 2 = 1 := by
  apply Subtype.ext; apply LinearEquiv.ext; intro x; simp [negIntOrth, pow_two]

theorem negIntOrth_comm (G : Matrix (Fin n) (Fin n) ℤ) (g : IntOrthGroup G) :
    Commute (negIntOrth G) g := by
  apply Subtype.ext; apply LinearEquiv.ext; intro x
  change -(g.val x) = g.val (-x)
  rw [map_neg]

/-- **Lemma 10.3(b) (`cartan_finite_order_alt`, finite-quotient version)**:
Let `X, U ∈ O(L)` with `IsOfFinOrder X`, `e ∈ L ⊗ ℝ` of norm `Q(e, e) = 2` (NOT assumed in `L`),
`U_ℝ = I - e Q(e, ·)`, and `s ∈ R_{-2}(L)` with `s U s⁻¹ = X U X⁻¹`. Then BOTH `⟨X, U⟩` and
`⟨-X, U⟩` have finite image in `O(L) / R_{-2}(L)`. -/
theorem cartan_finite_order_alt_finite_quotient {G : Matrix (Fin n) (Fin n) ℤ}
    (hG : G.transpose = G)
    (X U : IntOrthGroup G) (hX_fin : IsOfFinOrder X)
    (e : Fin n → ℝ) (he2 : matBilin ℝ G e e = 2)
    (hU : ∀ x : Fin n → ℚ, (fun i => ((U.val x) i : ℝ)) =
      (fun i => (x i : ℝ)) - matBilin ℝ G e (fun i => (x i : ℝ)) • e)
    (s : IntOrthGroup G) (hs : s ∈ reflSubgroup hG)
    (hconj : s * U * s⁻¹ = X * U * X⁻¹) :
    haveI : (reflSubgroup hG).Normal := reflSubgroup_normal hG
    Finite ((Subgroup.closure ({X, U} : Set (IntOrthGroup G))).map
      (QuotientGroup.mk' (reflSubgroup hG))) ∧
    Finite ((Subgroup.closure ({negIntOrth G * X, U} : Set (IntOrthGroup G))).map
      (QuotientGroup.mk' (reflSubgroup hG))) := by
  haveI : (reflSubgroup hG).Normal := reflSubgroup_normal hG
  let R := reflSubgroup hG
  let π := QuotientGroup.mk' R
  have hU2 : U ^ 2 = 1 := sq_eq_one_of_real_reflection U e he2 hU
  have hU_fin : IsOfFinOrder (π U) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by rw [← map_pow, hU2, map_one]⟩
  have hX_fin' : IsOfFinOrder (π X) := isOfFinOrder_map π hX_fin
  have hs1 : π s = 1 := (QuotientGroup.eq_one_iff s).mpr hs
  have hcomm : Commute (π U) (π X) := by
    have h1 := congrArg π hconj
    simp only [map_mul, map_inv, hs1, one_mul, inv_one, mul_one] at h1
    -- `π U = π X * π U * (π X)⁻¹`, so `π U * π X = π X * π U`!
    calc π U * π X = (π X * π U * (π X)⁻¹) * π X := by rw [← h1]
      _ = π X * π U := by group
  have hnegX_fin : IsOfFinOrder (π (negIntOrth G * X)) := by
    have hneg_fin : IsOfFinOrder (negIntOrth G) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, negIntOrth_sq G⟩
    exact isOfFinOrder_map π ((negIntOrth_comm G X).isOfFinOrder_mul hneg_fin hX_fin)
  have hcomm_neg : Commute (π U) (π (negIntOrth G * X)) := by
    rw [map_mul]
    have hcu : Commute (π U) (π (negIntOrth G)) :=
      ((negIntOrth_comm G U).symm).map π
    exact hcu.mul_right hcomm
  refine ⟨?_, ?_⟩
  · have heq : ({X, U} : Set (IntOrthGroup G)) = {U, X} := Set.pair_comm X U
    rw [heq]
    exact finite_quotient_of_commuting_finOrder R U X hU_fin hX_fin' hcomm
  · have heq : ({negIntOrth G * X, U} : Set (IntOrthGroup G)) = {U, negIntOrth G * X} :=
      Set.pair_comm _ _
    rw [heq]
    exact finite_quotient_of_commuting_finOrder R U (negIntOrth G * X) hU_fin hnegX_fin hcomm_neg

/-- **Lemma 10.3(b) (`cartan_finite_order_alt`, infinite-index version)**:
Under the hypotheses above, if `[O(L) : R_{-2}(L)] = ∞`, then BOTH `⟨X, U⟩` and `⟨-X, U⟩`
have infinite index in `O(L)`. -/
theorem cartan_finite_order_alt_index_eq_zero {G : Matrix (Fin n) (Fin n) ℤ}
    (hG : G.transpose = G)
    (X U : IntOrthGroup G) (hX_fin : IsOfFinOrder X)
    (e : Fin n → ℝ) (he2 : matBilin ℝ G e e = 2)
    (hU : ∀ x : Fin n → ℚ, (fun i => ((U.val x) i : ℝ)) =
      (fun i => (x i : ℝ)) - matBilin ℝ G e (fun i => (x i : ℝ)) • e)
    (s : IntOrthGroup G) (hs : s ∈ reflSubgroup hG)
    (hconj : s * U * s⁻¹ = X * U * X⁻¹)
    (hR_inf : (reflSubgroup hG).index = 0) :
    (Subgroup.closure ({X, U} : Set (IntOrthGroup G))).index = 0 ∧
    (Subgroup.closure ({negIntOrth G * X, U} : Set (IntOrthGroup G))).index = 0 := by
  haveI : (reflSubgroup hG).Normal := reflSubgroup_normal hG
  obtain ⟨h1, h2⟩ := cartan_finite_order_alt_finite_quotient hG X U hX_fin e he2 hU s hs hconj
  exact ⟨subgroup_index_eq_zero_of_finite_quotient (reflSubgroup hG) hR_inf _ h1,
    subgroup_index_eq_zero_of_finite_quotient (reflSubgroup hG) hR_inf _ h2⟩

/-- **Lemma 10.3(b) (Signed `O^+(L)` version for `J = -U`)**:
If `Oplus ≤ IntOrthGroup G` is ANY subgroup containing `R_{-2}(L)` (for instance `O^+(L)`),
and `X, J ∈ Oplus` with `J = -U`, then `⟨X, J⟩` has finite image in `Oplus / R_{-2}(L)` and
infinite index in `O(L)` whenever `[O(L) : R_{-2}(L)] = ∞`. -/
theorem cartan_finite_order_alt_signed_plus {G : Matrix (Fin n) (Fin n) ℤ}
    (hG : G.transpose = G)
    (Oplus : Subgroup (IntOrthGroup G))
    (X U : IntOrthGroup G) (hX_fin : IsOfFinOrder X)
    (e : Fin n → ℝ) (he2 : matBilin ℝ G e e = 2)
    (hU : ∀ x : Fin n → ℚ, (fun i => ((U.val x) i : ℝ)) =
      (fun i => (x i : ℝ)) - matBilin ℝ G e (fun i => (x i : ℝ)) • e)
    (s : IntOrthGroup G) (hs : s ∈ reflSubgroup hG)
    (hconj : s * U * s⁻¹ = X * U * X⁻¹)
    (hX_plus : X ∈ Oplus) (hJ_plus : negIntOrth G * U ∈ Oplus) :
    Finite ((Subgroup.closure ({⟨X, hX_plus⟩, ⟨negIntOrth G * U, hJ_plus⟩} : Set Oplus)).map
      (QuotientGroup.mk' (reflSubgroupPlus hG Oplus))) ∧
    ((reflSubgroup hG).index = 0 →
      (Subgroup.closure ({X, negIntOrth G * U} : Set (IntOrthGroup G))).index = 0) := by
  haveI : (reflSubgroup hG).Normal := reflSubgroup_normal hG
  let J : IntOrthGroup G := negIntOrth G * U
  have hU2 : U ^ 2 = 1 := sq_eq_one_of_real_reflection U e he2 hU
  have hJ2 : J ^ 2 = 1 := by
    change (negIntOrth G * U) ^ 2 = 1
    rw [(negIntOrth_comm G U).mul_pow, negIntOrth_sq, hU2, one_mul]
  have hJ_fin_amb : IsOfFinOrder (QuotientGroup.mk' (reflSubgroup hG) J) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by rw [← map_pow, hJ2, map_one]⟩
  have hX_fin_amb : IsOfFinOrder (QuotientGroup.mk' (reflSubgroup hG) X) :=
    isOfFinOrder_map (QuotientGroup.mk' (reflSubgroup hG)) hX_fin
  have hs1_amb : QuotientGroup.mk' (reflSubgroup hG) s = 1 :=
    (QuotientGroup.eq_one_iff s).mpr hs
  have hconjJ_amb : s * J * s⁻¹ = X * J * X⁻¹ := by
    change s * (negIntOrth G * U) * s⁻¹ = X * (negIntOrth G * U) * X⁻¹
    have hcs : s * negIntOrth G = negIntOrth G * s := (negIntOrth_comm G s).eq.symm
    have hcX : X * negIntOrth G = negIntOrth G * X := (negIntOrth_comm G X).eq.symm
    calc s * (negIntOrth G * U) * s⁻¹ = (s * negIntOrth G) * U * s⁻¹ := by group
      _ = (negIntOrth G * s) * U * s⁻¹ := by rw [hcs]
      _ = negIntOrth G * (s * U * s⁻¹) := by group
      _ = negIntOrth G * (X * U * X⁻¹) := by rw [hconj]
      _ = (negIntOrth G * X) * U * X⁻¹ := by group
      _ = (X * negIntOrth G) * U * X⁻¹ := by rw [← hcX]
      _ = X * (negIntOrth G * U) * X⁻¹ := by group
  have hcomm_amb : Commute (QuotientGroup.mk' (reflSubgroup hG) J)
      (QuotientGroup.mk' (reflSubgroup hG) X) := by
    have h1 := congrArg (QuotientGroup.mk' (reflSubgroup hG)) hconjJ_amb
    simp only [map_mul, map_inv, hs1_amb, one_mul, inv_one, mul_one] at h1
    calc QuotientGroup.mk' (reflSubgroup hG) J * QuotientGroup.mk' (reflSubgroup hG) X
        = (QuotientGroup.mk' (reflSubgroup hG) X * QuotientGroup.mk' (reflSubgroup hG) J *
            (QuotientGroup.mk' (reflSubgroup hG) X)⁻¹) *
            QuotientGroup.mk' (reflSubgroup hG) X := by rw [← h1]
      _ = QuotientGroup.mk' (reflSubgroup hG) X * QuotientGroup.mk' (reflSubgroup hG) J := by group
  have hfin_amb : Finite ((Subgroup.closure ({X, J} : Set (IntOrthGroup G))).map
      (QuotientGroup.mk' (reflSubgroup hG))) := by
    rw [Set.pair_comm X J]
    exact finite_quotient_of_commuting_finOrder (reflSubgroup hG) J X hJ_fin_amb hX_fin_amb hcomm_amb
  refine ⟨?_, fun hR_inf => subgroup_index_eq_zero_of_finite_quotient (reflSubgroup hG) hR_inf _ hfin_amb⟩
  apply finite_quotient_plus_of_amb hG Oplus
  have hmap : (Subgroup.closure ({⟨X, hX_plus⟩, ⟨J, hJ_plus⟩} : Set Oplus)).map Oplus.subtype =
      Subgroup.closure ({X, J} : Set (IntOrthGroup G)) := by
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton]; rfl
  rw [hmap]
  exact hfin_amb

end HGM.Lorentzian.CartanPath
