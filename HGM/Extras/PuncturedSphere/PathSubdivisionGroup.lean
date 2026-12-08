import HGM.Extras.PuncturedSphere.PathSubdivision
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-! # A local-to-global subgroup criterion from actual path subdivision

For chosen reference paths from the basepoint, a path is turned into a
based loop by adjoining its two references. Reference paths at adjacent
subdivision vertices cancel in the fundamental group. Consequently a
subgroup containing all loops associated to individual open-cover pieces
contains every actual based loop.
-/

noncomputable section

namespace HGM.Extras.PathSubdivision

open Set
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X] {b x y z : X}

/-- The actual fundamental-group class of a based continuous loop. -/
def loopClass (p : Path b b) : FundamentalGroup X b :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)

theorem loopClass_homotopic {p q : Path b b} (h : p.Homotopic q) :
    loopClass p = loopClass q := Quotient.sound h

/-- Close a path by the chosen references from the basepoint. -/
def basedClass (r : (x : X) → Path b x) {x y : X} (p : Path x y) :
    FundamentalGroup X b :=
  loopClass (((r x).trans p).trans (r y).symm)

theorem basedClass_homotopic (r : (x : X) → Path b x) {p q : Path x y}
    (h : p.Homotopic q) : basedClass r p = basedClass r q :=
  loopClass_homotopic (((Path.Homotopic.refl (r x)).hcomp h).hcomp
    (Path.Homotopic.refl (r y).symm))

theorem basedClass_refl (r : (x : X) → Path b x) (x : X) :
    basedClass r (Path.refl x) = 1 := by
  change Path.Homotopic.Quotient.mk (((r x).trans (Path.refl x)).trans (r x).symm) =
    Path.Homotopic.Quotient.refl b
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.trans_symm]

/-- The common reference cancels. Mathlib's endomorphism multiplication
traverses the right factor first, accounting for the displayed order. -/
theorem basedClass_trans (r : (x : X) → Path b x) (p : Path x y) (q : Path y z) :
    basedClass r (p.trans q) = basedClass r q * basedClass r p := by
  change Path.Homotopic.Quotient.mk
      (((r x).trans (p.trans q)).trans (r z).symm) =
    Path.Homotopic.Quotient.trans
      (Path.Homotopic.Quotient.mk (((r x).trans p).trans (r y).symm))
      (Path.Homotopic.Quotient.mk (((r y).trans q).trans (r z).symm))
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk (r y)))
    (Path.Homotopic.Quotient.mk (r y))]
  simp only [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

theorem basedClass_symm (r : (x : X) → Path b x) (p : Path x y) :
    basedClass r p.symm = (basedClass r p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← basedClass_trans, basedClass_homotopic r (Path.Homotopic.trans_symm p),
    basedClass_refl]

theorem basedClass_source (r : (x : X) → Path b x)
    (hr : (r b).Homotopic (Path.refl b)) (p : Path b y) :
    basedClass r p = loopClass (p.trans (r y).symm) := by
  apply loopClass_homotopic
  exact ((hr.hcomp (Path.Homotopic.refl p)).trans
    (Path.Homotopic.refl_trans p)).hcomp (Path.Homotopic.refl (r y).symm)

theorem basedClass_cast (r : (x : X) → Path b x) (p : Path x y)
    {x' y' : X} (hx : x' = x) (hy : y' = y) :
    basedClass r (p.cast hx hy) = basedClass r p := by
  cases hx
  cases hy
  rfl

theorem basedClass_loop (r : (x : X) → Path b x)
    (hr : (r b).Homotopic (Path.refl b)) (p : Path b b) :
    basedClass r p = loopClass p := by
  have h : Path.Homotopic.Quotient.mk (r b) = Path.Homotopic.Quotient.refl b :=
    Quotient.sound hr
  have hunit : Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.refl b) =
      Path.Homotopic.Quotient.refl b := rfl
  change Path.Homotopic.Quotient.mk (((r b).trans p).trans (r b).symm) =
    Path.Homotopic.Quotient.mk p
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, h,
    Path.Homotopic.Quotient.refl_trans, hunit,
    Path.Homotopic.Quotient.trans_refl]

/-- Membership of the finitely many closed-up actual path pieces implies
membership of their concatenation. -/
theorem concatSubpaths_basedClass_mem (p : Path x y) (t : ℕ → I)
    (r : (x : X) → Path b x) (H : Subgroup (FundamentalGroup X b)) (n : ℕ)
    (hpieces : ∀ k < n, basedClass r (subpath p (t k) (t (k + 1))) ∈ H) :
    basedClass r (concatSubpaths p t n) ∈ H := by
  induction n with
  | zero => simpa only [concatSubpaths, basedClass_refl] using H.one_mem
  | succ n ih =>
    rw [concatSubpaths, basedClass_trans]
    exact H.mul_mem (hpieces n (by omega)) (ih (fun k hk => hpieces k (by omega)))

/-- An open-cover local-to-global criterion for actual fundamental-group
classes, proved using compact path subdivision and cancellation of references. -/
theorem loopClass_mem_of_openCover (b : X) (H : Subgroup (FundamentalGroup X b))
    (r : (x : X) → Path b x) (hr : (r b).Homotopic (Path.refl b))
    {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : Set.univ ⊆ ⋃ i, U i)
    (hlocal : ∀ i {x y : X} (q : Path x y), Set.range q ⊆ U i → basedClass r q ∈ H)
    (p : Path b b) : loopClass p ∈ H := by
  obtain ⟨S⟩ := exists_openSubdivision p U hU (fun _ _ => hcover (Set.mem_univ _))
  have hcat : basedClass r (concatSubpaths p S.point S.n) ∈ H := by
    apply concatSubpaths_basedClass_mem
    intro k hk
    obtain ⟨i, hi⟩ := S.subordinate k hk
    exact hlocal i _ hi
  have hassembled : basedClass r S.assembled ∈ H := by
    simpa only [OpenSubdivision.assembled, basedClass_cast] using hcat
  rw [basedClass_homotopic r S.assembled_homotopic, basedClass_loop r hr p] at hassembled
  exact hassembled

/-- The corresponding subgroup criterion in the actual fundamental group. -/
theorem subgroup_eq_top_of_openCover (b : X) (H : Subgroup (FundamentalGroup X b))
    (r : (x : X) → Path b x) (hr : (r b).Homotopic (Path.refl b))
    {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : Set.univ ⊆ ⋃ i, U i)
    (hlocal : ∀ i {x y : X} (q : Path x y), Set.range q ⊆ U i → basedClass r q ∈ H) :
    H = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  exact loopClass_mem_of_openCover b H r hr U hU hcover hlocal p

end HGM.Extras.PathSubdivision
