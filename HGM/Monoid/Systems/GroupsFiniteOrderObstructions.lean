import HGM.Monoid.Systems.GroupsFiniteOrder
import HGM.Monoid.Systems.GroupsPaired

/-!
# The finite-order obstruction to disjoint phased tables

This is the consequence of `lem:finite-order` recorded immediately after
`prop:phased-pingpong` in Part I.
-/

namespace HGM.Reversible

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem Standing.finite_order_A_no_disjoint_orthogonalPhased
    {S : System V} (hS : Standing S) (hν : S.ν = -1)
    (hd : 1 < Module.finrank ℝ V) (hA : IsOfFinOrder S.A)
    {m : ℕ} (C : OrthogonalFiniteOrderTable S m) : ¬ C.Disjoint := by
  intro hsep
  exact hS.reduced.finite_order_A_not_free_pair hν hd hA
    (orthogonalPhased_projective_pingpong S hS hν hd C hsep).1

end HGM.Reversible
