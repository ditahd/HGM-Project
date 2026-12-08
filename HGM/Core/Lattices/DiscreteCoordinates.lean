import HGM.Core.Lattices.Discrete
import HGM.Core.Lattices.ScalarExtension

/-! # Full-lattice stabilizers are discrete in actual real matrix coordinates -/

noncomputable section

namespace HGM.Core.Lattices

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (M : Submodule ℤ V) [DiscreteTopology M] [IsZLattice ℝ M]
  [Fintype (LatticeBasisIndex M)] [DecidableEq (LatticeBasisIndex M)]

theorem lattice_group_matrix_discrete (Γ : Subgroup (V ≃ₗ[ℝ] V))
    (hΓ : Γ ≤ latticeStabilizer M) :
    DiscreteTopology (Γ.map (HGM.Zariski.matrixOfEquiv (fullRealBasis M))) := by
  apply matrixGroup_discrete_of_integral
  rintro g ⟨h, hh, rfl⟩ i j
  have hj : fullRealBasis M j ∈ M :=
    (le_of_eq (fullRealBasis_integerSpan M)) (Submodule.subset_span (Set.mem_range_self j))
  have hg : h (fullRealBasis M j) ∈ M :=
    ((mem_latticeStabilizer M h).mp (hΓ hh) (fullRealBasis M j)).mpr hj
  let x : M := ⟨h (fullRealBasis M j), hg⟩
  refine ⟨(Module.Free.chooseBasis ℤ M).repr x i, ?_⟩
  change (((Module.Free.chooseBasis ℤ M).repr x i : ℤ) : ℝ) =
    HGM.Zariski.linearCoord (fullRealBasis M) h (false,i,j)
  rw [HGM.Zariski.linearCoord_forward]
  exact (Module.Basis.ofZLatticeBasis_repr_apply
    (K := ℝ) (L := M) (b := Module.Free.chooseBasis ℤ M) x i).symm

theorem latticeStabilizer_matrix_discrete :
    DiscreteTopology ((latticeStabilizer M).map
      (HGM.Zariski.matrixOfEquiv (fullRealBasis M))) :=
  lattice_group_matrix_discrete M _ le_rfl

end HGM.Core.Lattices
