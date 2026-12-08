import HGM.Lorentzian
import Lean.Util.CollectAxioms

/-!
# Part II (Lorentzian) Verification (`VerifyLorentzian.lean`)

Run `lake build HGM.Lorentzian` and then `lake env lean VerifyLorentzian.lean`.
All universal Part II headline theorems (`theorem_D_raw_integral_companions`,
`theorem_D_universal`, `theorem_D_complete_lorentzian`) are unconditional
(zero external literature hypotheses, zero external certificate hypotheses) and
verified to depend solely on Lean's three standard foundational axioms.
This check covers the entire imported Lorentzian dependency closure; it does
not check unimported Monoid or Dwork modules.
-/

#check HGM.Lorentzian.theorem_D_raw_integral_companions
#print axioms HGM.Lorentzian.theorem_D_raw_integral_companions
#print axioms HGM.Lorentzian.exists_integral_lorentzian_triple_of_literal_companions
#print axioms HGM.Core.HoroballCusp.HoroballCert.compatible_cusp_no_separating_root
#print axioms HGM.Core.HoroballCusp.HoroballCert.cusp_sup_reflections_index_eq_zero
#check HGM.Lorentzian.theorem_D_universal
#print axioms HGM.Lorentzian.theorem_D_universal
#print axioms HGM.Lorentzian.theorem_D_complete_lorentzian
#print axioms HGM.Lorentzian.theorem_D_seven_families
#print axioms HGM.Lorentzian.theorem_E_eight_families
#print axioms HGM.Lorentzian.lorentzian_traceDifference_gt_two
#print axioms HGM.Lorentzian.lorentzian_no_common_power_composition
#print axioms HGM.Lorentzian.lorentzian_complex_pair_primitive
#print axioms HGM.Lorentzian.lorentzian_no_complex_block_system
#print axioms HGM.BlockSystems.primitivePair_of_rankOne_unitCircle_trace_gap
#print axioms HGM.Lorentzian.scalar_shift_rigidity
#print axioms HGM.Lorentzian.normalized_scalar_shift_eq_one
#print axioms HGM.Lorentzian.exists_spectral_triple_of_lorentz_isometries
#print axioms HGM.Lorentzian.integral_core_of_integral_spectra
#print axioms HGM.Lorentzian.odd_of_symmetric_invariant_form
#print axioms HGM.Lorentzian.lorentzian_of_invariant_lorentz_form
#print axioms HGM.Lorentzian.lorentzian_of_companion_invariant_form
#print axioms HGM.Core.CoxeterTits.closed_chamber_orbit_unique_of_roots
#print axioms HGM.MonomialTrace.norm_trace_sub_le_two
#print axioms HGM.Lorentzian.CuspReflectionData.cartan_path_25_thin
#print axioms HGM.Lorentzian.PolyhedralCertificates.A1_1_1_7_B2_24_cert_proved
#print axioms HGM.Lorentzian.PolyhedralCertificates.A1_1_1_7_B2_20_cert_proved
#print axioms HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15_cert_proved
#print axioms HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_cert_proved
#print axioms HGM.Lorentzian.PolyhedralBarrier.polyhedral_deg9_eight_thin
#print axioms HGM.Lorentzian.McKeeSmyth.mcKeeSmythExhaustive_proved
#print axioms HGM.Lorentzian.PoincarePolyhedron.epsteinPetronioPoincare_proved
#print axioms HGM.Lorentzian.PoincarePolyhedron.epsteinPetronioPoincareCore_proved
#print axioms HGM.Lorentzian.PoincareCertificates.A1_1_1_3_5_B2_30_cert_core_proved
#print axioms HGM.Lorentzian.PoincareBarrier.poincare_A1_1_1_3_5_B2_30_thin
#print axioms HGM.Lorentzian.GeneralObstructions.zariski_dense_of_spanning_timelike_reflections
#print axioms HGM.Lorentzian.GeneralObstructions.lorentzian_free_product_thinness_obstruction
#print axioms HGM.Lorentzian.SeedARealization.seed_A_family_realization
#print axioms HGM.Lorentzian.RationalCore.Model.intrinsic_star_witness
#print axioms HGM.Lorentzian.IntrinsicStarWitness.star_witnesses_intrinsic
#print axioms HGM.Lorentzian.SeparatorAndCongruence.canonical_separator_certificate
#print axioms HGM.Lorentzian.SeparatorAndCongruence.separator_45_thin
#print axioms HGM.Lorentzian.SeparatorAndCongruence.separator_primary_partition
#print axioms HGM.Lorentzian.CartanPath.cartan_path_index_eq_zero
#print axioms HGM.Lorentzian.CartanPath.cartan_finite_order_alt_index_eq_zero
#print axioms HGM.Lorentzian.SeparatorAndCongruence.congruence_separator_complete
#print axioms HGM.Lorentzian.ClassificationConverse.classify_lorentzian_converse
#print axioms HGM.Lorentzian.RationalCore.realization_of_raw_integral_companions
#print axioms HGM.Lorentzian.CanonicalCusp.canonical_cusp

-- Mathematical premise check (transitive type closure), separate from the foundational-axiom check.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let collectTypeClosure (rootType : Expr) : NameSet :=
    Id.run do
      let mut visited : NameSet := {}
      let mut stack : List Name := rootType.getUsedConstants.toList
      while !stack.isEmpty do
        match stack with
        | [] => break
        | c :: rest =>
          stack := rest
          if !visited.contains c then
            visited := visited.insert c
            if (`HGM).isPrefixOf c then
              if let some info := env.find? c then
                for n in info.type.getUsedConstants do
                  if !visited.contains n then stack := n :: stack
                if let .defnInfo d := info then
                  for n in d.value.getUsedConstants do
                    if !visited.contains n then stack := n :: stack
      return visited
  let removed : List Name :=
    [`HGM.Lorentzian.CuspReflection.NikulinRank79Non2Reflective,
     `HGM.Lorentzian.CuspReflection.BrandhorstMezzedimiNonBorcherds,
     `HGM.Lorentzian.Classification.McKeeSmythExhaustive,
     `HGM.Lorentzian.PoincareBarrier.EpsteinPetronioPoincare,
     `HGM.Lorentzian.PoincareBarrier.EpsteinPetronioPoincareCore,
     `HGM.Lorentzian.PolyhedralBarrier.A1_1_1_7_B2_24_Cert,
     `HGM.Lorentzian.PolyhedralBarrier.A1_1_1_7_B2_20_Cert,
     `HGM.Lorentzian.PolyhedralBarrier.A1_1_1_9_B2_15_Cert,
     `HGM.Lorentzian.PolyhedralBarrier.A1_1_1_3_12_B2_20_Cert,
     `HGM.Lorentzian.PoincareBarrier.A1_1_1_3_5_B2_30_DirichletCertSatisfied,
     `HGM.Lorentzian.PoincareBarrier.A1_1_1_3_5_B2_30_DirichletCertCoreSatisfied]
  let retained : List Name := []
  for name in [`HGM.Lorentzian.theorem_D_universal,
      `HGM.Lorentzian.theorem_D_raw_integral_companions,
      `HGM.Lorentzian.theorem_D_complete_lorentzian] do
    let some info := env.find? name | throwError m!"Missing headline theorem: {name}"
    let constants := collectTypeClosure info.type
    let unwanted := removed.filter constants.contains
    let missing := retained.filter fun n => !constants.contains n
    unless unwanted.isEmpty && missing.isEmpty do
      throwError m!"Premise audit failed for {name}: unwanted={unwanted}, missing={missing}"
    logInfo m!"PREMISE AUDIT PASS: {name} (transitive type closure: 0 literature + 0 certificate hypotheses)"

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := env.constants.toList.filterMap fun (name, _) =>
    let projectModule := (env.getModuleIdxFor? name).bind (env.header.modules[·]?)
    if projectModule.any (fun m => (`HGM).isPrefixOf m.module) then some name else none
  if names.isEmpty then
    throwError "No HGM declarations found: refusing a vacuous environment audit"
  let collectAll : Lean.CollectAxioms.M Unit := names.forM Lean.CollectAxioms.collect
  let (_, state) := (collectAll.run env).run {}
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let forbidden := state.axioms.toList.filter fun ax => !allowed.contains ax
  if !forbidden.isEmpty then
    throwError m!"Non-standard axioms in Lorentzian dependency closure: {forbidden}"
  let projectModules := env.header.modules.toList.filterMap fun m =>
    if (`HGM).isPrefixOf m.module then some m.module else none
  logInfo m!"LORENTZIAN VERIFY PASS: {projectModules.length} HGM modules, {names.length} declarations, axioms = {state.axioms.toList}"
