import HGM.Core.FreeGroups.FreeProductCyclic

/-!
# Abelian subgroups of cyclic free products

The power dependence of commuting elements alone does not imply cyclicity.
Here a shortest nontrivial subgroup word supplies an actual generator: reduced
commuting words have a common prefix, and removing that prefix decreases
syllable length.
-/

noncomputable section

namespace HGM.Core.FreeProduct

open Monoid.CoprodI

universe u

variable {ι : Type*} {M : ι → Type*} [∀ i, Group (M i)]

/-- Nonempty commuting words have the same or opposite orientation relative
to a cyclically reduced word, for an arbitrarily indexed free product. -/
theorem commuting_word_endpoints {i j k l : ι} (u : NeWord M i j)
    (_hij : i ≠ j) (v : NeWord M k l) (hc : Commute u.prod v.prod) :
    (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
  classical
  by_cases hjk : j = k
  · by_cases hli : l = i
    · exact Or.inr ⟨hjk.symm, hli⟩
    · subst k
      have hexact := syllableLength_mul_eq_of_boundary_ne v.toWord u.toWord (by
        intro a ha b hb
        simp only [NeWord.toWord, NeWord.toList_getLast?, Option.mem_some_iff] at ha
        simp only [NeWord.toWord, NeWord.toList_head?, Option.mem_some_iff] at hb
        subst a; subst b
        exact hli)
      have hstrict := syllableLength_mul_lt_of_boundary_eq u.toWord v.toWord
        ⟨j, u.last⟩ ⟨j, v.head⟩ u.toList_getLast? v.toList_head? rfl
      change syllableLength (v.prod * u.prod) = _ at hexact
      change syllableLength (u.prod * v.prod) < _ at hstrict
      rw [hc.eq, hexact] at hstrict
      omega
  · by_cases hli : l = i
    · subst l
      have hexact := syllableLength_mul_eq_of_boundary_ne u.toWord v.toWord (by
        intro a ha b hb
        simp only [NeWord.toWord, NeWord.toList_getLast?, Option.mem_some_iff] at ha
        simp only [NeWord.toWord, NeWord.toList_head?, Option.mem_some_iff] at hb
        subst a; subst b
        exact hjk)
      have hstrict := syllableLength_mul_lt_of_boundary_eq v.toWord u.toWord
        ⟨i, v.last⟩ ⟨i, u.head⟩ v.toList_getLast? u.toList_head? rfl
      change syllableLength (u.prod * v.prod) = _ at hexact
      change syllableLength (v.prod * u.prod) < _ at hstrict
      rw [← hc.eq, hexact] at hstrict
      omega
    · have he : (NeWord.append u hjk v).toWord.prod =
          (NeWord.append v hli u).toWord.prod := by
        change (NeWord.append u hjk v).prod = (NeWord.append v hli u).prod
        simpa only [NeWord.append_prod] using hc.eq
      have hwords : (NeWord.append u hjk v).toWord =
          (NeWord.append v hli u).toWord :=
        (Monoid.CoprodI.Word.equiv).symm.injective he
      have hfirst := congrArg
        (fun w : Monoid.CoprodI.Word M => w.toList.head?.map Sigma.fst) hwords
      have hlast := congrArg
        (fun w : Monoid.CoprodI.Word M => w.toList.getLast?.map Sigma.fst) hwords
      have hik : i = k := by
        simpa [NeWord.toWord, NeWord.toList_head?] using hfirst
      have hlj : l = j := by
        simpa [NeWord.toWord, NeWord.toList_getLast?] using hlast
      exact Or.inl ⟨hik.symm, hlj⟩

/-- With matching orientations, group commutation is literal list commutation. -/
theorem reduced_lists_commute {i j : ι} (hij : i ≠ j) (u v : NeWord M i j)
    (hc : Commute u.prod v.prod) : u.toList ++ v.toList = v.toList ++ u.toList := by
  classical
  have he : (NeWord.append u hij.symm v).toWord.prod =
      (NeWord.append v hij.symm u).toWord.prod := by
    change (NeWord.append u hij.symm v).prod = (NeWord.append v hij.symm u).prod
    simpa only [NeWord.append_prod] using hc.eq
  have hwords : (NeWord.append u hij.symm v).toWord =
      (NeWord.append v hij.symm u).toWord :=
    (Monoid.CoprodI.Word.equiv).symm.injective he
  exact congrArg Monoid.CoprodI.Word.toList hwords

private theorem exists_neWord_of_ne_one (g : Monoid.CoprodI M) (hg : g ≠ 1) :
    ∃ (i j : ι) (w : NeWord M i j), w.prod = g := by
  classical
  let w : Monoid.CoprodI.Word M := Monoid.CoprodI.Word.equiv g
  have hwprod : w.prod = g := (Monoid.CoprodI.Word.equiv).symm_apply_apply _
  have hwne : w ≠ .empty := by
    intro h
    apply hg
    rw [← hwprod, h, Monoid.CoprodI.Word.prod_empty]
  obtain ⟨i, j, nw, hnw⟩ := NeWord.of_word w hwne
  exact ⟨i, j, nw, (congrArg Monoid.CoprodI.Word.prod hnw).trans hwprod⟩

private theorem prefix_of_commuting_lists {A : Type*} (u v : List A)
    (hc : u ++ v = v ++ u) (hlen : u.length ≤ v.length) :
    ∃ r, v = u ++ r := by
  rcases List.append_eq_append_iff.mp hc with ⟨r, hr, _⟩ | ⟨r, hr, _⟩
  · exact ⟨r, hr⟩
  · have hlength := congrArg List.length hr
    simp only [List.length_append] at hlength
    have hz : r.length = 0 := by omega
    have hrnil := List.length_eq_zero_iff.mp hz
    exact ⟨[], by simpa [hrnil] using hr.symm⟩

/-- A shortest conjugate is either contained in one factor or has different
initial and terminal factors. -/
theorem exists_conjugate_normal_indexed (g : Monoid.CoprodI M) (hg : g ≠ 1) :
    ∃ c : Monoid.CoprodI M,
      (∃ (i : ι) (a : M i), a ≠ 1 ∧ c * g * c⁻¹ = Monoid.CoprodI.of a) ∨
      (∃ (i j : ι) (w : NeWord M i j), i ≠ j ∧ c * g * c⁻¹ = w.prod) := by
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


/-- A commutative group embedded in the centralizer of a cyclically reduced
word is cyclic. The proof constructs a shortest nontrivial generator. -/
theorem isCyclic_of_cyclically_reduced_commuting_image
    {A : Type*} [Group A] (F : A →* Monoid.CoprodI M) (hF : Function.Injective F)
    (hcomm : ∀ x y : A, x * y = y * x)
    {i j : ι} (u : NeWord M i j) (hij : i ≠ j)
    (hcentral : ∀ d : A, Commute u.prod (F d)) (hA : ∃ a : A, a ≠ 1) : IsCyclic A := by
  classical
  let P : ℕ → Prop := fun n => ∃ b : A, b ≠ 1 ∧ syllableLength (F b) = n
  have hP : ∃ n, P n := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨syllableLength (F a), a, ha, rfl⟩
  obtain ⟨b, hb, hblen⟩ := Nat.find_spec hP
  have hmin (d : A) (hd : d ≠ 1) : syllableLength (F b) ≤ syllableLength (F d) := by
    rw [hblen]
    exact Nat.find_min' hP ⟨d, hd, rfl⟩
  have hmapne (d : A) (hd : d ≠ 1) : F d ≠ 1 := by
    intro he
    exact hd (hF (he.trans F.map_one.symm))
  obtain ⟨k, l, v, hvprod⟩ := exists_neWord_of_ne_one (F b) (hmapne b hb)
  have hvends := commuting_word_endpoints u hij v (by rw [hvprod]; exact hcentral b)
  have hkl : k ≠ l := by
    rcases hvends with ⟨hk, hl⟩ | ⟨hk, hl⟩
    · simpa only [hk, hl] using hij
    · simpa only [hk, hl] using hij.symm
  have hFcomm (d e : A) : Commute (F d) (F e) := by
    change F d * F e = F e * F d
    rw [← F.map_mul, ← F.map_mul, hcomm d e]
  have hall : ∀ n : ℕ, ∀ d : A, syllableLength (F d) = n → d ∈ Subgroup.zpowers b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro d hdlen
      by_cases hd : d = 1
      · subst d; exact Subgroup.one_mem _
      have hstep (e : A) (we : NeWord M k l) (heprod : we.prod = F e)
          (helen : syllableLength (F e) = n) (hene : e ≠ 1) :
          e ∈ Subgroup.zpowers b := by
        have hc : Commute v.prod we.prod := by rw [hvprod, heprod]; exact hFcomm b e
        have hlen : v.toList.length ≤ we.toList.length := by
          have hm := hmin e hene
          rw [← hvprod, ← heprod] at hm
          change syllableLength v.toWord.prod ≤ syllableLength we.toWord.prod at hm
          simpa only [syllableLength_prod] using hm
        obtain ⟨r, hr⟩ := prefix_of_commuting_lists v.toList we.toList
          (reduced_lists_commute hkl v we hc) hlen
        let tw : Monoid.CoprodI.Word M :=
          { toList := r
            ne_one := by
              intro a ha
              apply we.toWord.ne_one a
              change a ∈ we.toList
              rw [hr]
              exact List.mem_append_right _ ha
            chain_ne := by
              have hh := we.toWord.chain_ne
              change we.toList.IsChain _ at hh
              rw [hr] at hh
              exact hh.suffix ⟨v.toList, rfl⟩ }
        have hprod : we.prod = v.prod * tw.prod := by
          change (we.toList.map (fun a => Monoid.CoprodI.of a.2)).prod =
            (v.toList.map (fun a => Monoid.CoprodI.of a.2)).prod *
              (r.map (fun a => Monoid.CoprodI.of a.2)).prod
          rw [hr, List.map_append, List.prod_append]
        have himage : F (b⁻¹ * e) = tw.prod := by
          rw [F.map_mul, F.map_inv, ← hvprod, ← heprod, hprod]
          simp only [inv_mul_cancel_left]
        have hshort : syllableLength (F (b⁻¹ * e)) < n := by
          rw [himage, syllableLength_prod]
          change r.length < n
          have hwlen : we.toList.length = n := by
            calc
              we.toList.length = syllableLength we.prod :=
                (syllableLength_prod we.toWord).symm
              _ = n := by rw [heprod]; exact helen
          have hlength := congrArg List.length hr
          simp only [List.length_append] at hlength
          have hp := List.length_pos_iff.mpr v.toList_ne_nil
          omega
        have htmem := ih (syllableLength (F (b⁻¹ * e))) hshort (b⁻¹ * e) rfl
        have hmul := (Subgroup.zpowers b).mul_mem (Subgroup.mem_zpowers b) htmem
        simpa only [mul_inv_cancel_left] using hmul
      obtain ⟨r, s, w, hwprod⟩ := exists_neWord_of_ne_one (F d) (hmapne d hd)
      have hc : Commute v.prod w.prod := by rw [hvprod, hwprod]; exact hFcomm b d
      rcases commuting_word_endpoints v hkl w hc with ⟨hr, hs⟩ | ⟨hr, hs⟩
      · subst r; subst s
        exact hstep d w hwprod hdlen hd
      · subst r; subst s
        have hdmem : d⁻¹ ∈ Subgroup.zpowers b :=
          hstep d⁻¹ w.inv (by simp only [NeWord.inv_prod, hwprod, F.map_inv])
            (by simpa only [F.map_inv, syllableLength_inv] using hdlen) (inv_ne_one.mpr hd)
        simpa only [inv_inv] using (Subgroup.zpowers b).inv_mem hdmem
  refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨b, ?_⟩
  rw [Subgroup.eq_top_iff']
  intro d
  exact hall (syllableLength (F d)) d rfl

/-- Every commutative group which injects into a free product of cyclic
groups is cyclic. -/
theorem isCyclic_of_injective_into_cyclic_freeProduct
    {A : Type*} [Group A] [∀ i, IsCyclic (M i)]
    (f : A →* Monoid.CoprodI M) (hf : Function.Injective f)
    (hcomm : ∀ x y : A, x * y = y * x) : IsCyclic A := by
  classical
  letI (i : ι) : CommGroup (M i) := IsCyclic.commGroup
  rcases subsingleton_or_nontrivial A with hA | hA
  · letI := hA
    infer_instance
  letI := hA
  obtain ⟨a, ha⟩ : ∃ a : A, a ≠ 1 := exists_ne 1
  have hfa : f a ≠ 1 := by
    intro he
    exact ha (hf (he.trans f.map_one.symm))
  obtain ⟨c, hc⟩ := exists_conjugate_normal_indexed (f a) hfa
  let F : A →* Monoid.CoprodI M := (MulAut.conj c).toMonoidHom.comp f
  have hF : Function.Injective F := (MulAut.conj c).injective.comp hf
  have hFcomm (d e : A) : Commute (F d) (F e) := by
    change F d * F e = F e * F d
    rw [← F.map_mul, ← F.map_mul, hcomm d e]
  rcases hc with ⟨i, z, hz, he⟩ | ⟨i, j, u, hij, he⟩
  · have hFa : F a = Monoid.CoprodI.of z := he
    have hrange : F.range ≤ (Monoid.CoprodI.of : M i →* Monoid.CoprodI M).range := by
      rintro _ ⟨d, rfl⟩
      obtain ⟨t, ht⟩ := exists_of_commute_of z hz (F d) (by
        rw [← hFa]
        exact hFcomm a d)
      exact ⟨t, ht⟩
    letI : IsCyclic ((Monoid.CoprodI.of : M i →* Monoid.CoprodI M).range) :=
      isCyclic_of_surjective (Monoid.CoprodI.of : M i →* Monoid.CoprodI M).rangeRestrict
        (Monoid.CoprodI.of : M i →* Monoid.CoprodI M).rangeRestrict_surjective
    letI : IsCyclic F.range := Subgroup.isCyclic_of_le hrange
    exact isCyclic_of_injective F.rangeRestrict
      (fun d e hde => hF (congrArg Subtype.val hde))
  · apply isCyclic_of_cyclically_reduced_commuting_image F hF hcomm u hij
    · intro d
      have hFa : F a = u.prod := he
      rw [← hFa]
      exact hFcomm a d
    · exact ⟨a, ha⟩

/-- The full source assertion with an explicit commutativity hypothesis. -/
theorem isCyclic_subgroup_of_commutative [∀ i, IsCyclic (M i)]
    (H : Subgroup (Monoid.CoprodI M)) (hcomm : ∀ x y : H, x * y = y * x) :
    IsCyclic H :=
  isCyclic_of_injective_into_cyclic_freeProduct H.subtype H.subtype_injective hcomm

/-- Every abelian subgroup of an arbitrarily indexed free product of cyclic
groups is cyclic. -/
theorem isCyclic_of_isMulCommutative_subgroup [∀ i, IsCyclic (M i)]
    (H : Subgroup (Monoid.CoprodI M)) [IsMulCommutative H] : IsCyclic H :=
  isCyclic_of_injective_into_cyclic_freeProduct H.subtype H.subtype_injective
    (fun x y => mul_comm x y)

/-- The same abelian-subgroup theorem for the manuscript's factor family. -/
theorem isCyclic_subgroup_of_factors {H K : Type u} [Group H] [Group K]
    [IsCyclic H] [IsCyclic K]
    (S : Subgroup (Monoid.CoprodI (PingPong.Factors H K))) [IsMulCommutative S] :
    IsCyclic S := by
  letI (i : Bool) : IsCyclic (PingPong.Factors H K i) := by
    cases i <;> simp only [PingPong.Factors] <;> infer_instance
  exact isCyclic_of_isMulCommutative_subgroup S

end HGM.Core.FreeProduct
