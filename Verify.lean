import HGM
import Lean.Util.CollectAxioms

/-!
# Headline Axiom & Environment Verification (`Verify.lean`)

Run `lake env lean Verify.lean` after `lake build` to:
1. Print the transitive axioms of every headline theorem across all three parts.
2. Verify programmatically via `Lean.CollectAxioms` that every single declaration
   in the transitive closure of `HGM` depends exclusively on Lean's three standard
   foundational axioms: `propext`, `Classical.choice`, and `Quot.sound`.
-/

-- Part I (Monoid)
#print axioms HGM.Monoid.theorem_A
#print axioms HGM.Monoid.theorem_B_a
#print axioms HGM.Monoid.theorem_B_b
#print axioms HGM.Monoid.theorem_B_b_thin
#print axioms HGM.Monoid.theorem_B_c
#print axioms HGM.Monoid.theorem_B_d_factorization
#print axioms HGM.Monoid.theorem_B_d_all_dimensions
#print axioms HGM.Monoid.theorem_B_d_optimal
#print axioms HGM.Monoid.theorem_C_a
#print axioms HGM.Monoid.theorem_C_b
#print axioms HGM.Monoid.monoid_saturation_and_threshold
#print axioms HGM.Monoid.finite_order_products_group
#print axioms HGM.Monoid.finite_order_products_thin
#print axioms HGM.Monoid.finite_order_products_from_manuscript
#print axioms HGM.Monoid.base_triple_thin_families
#print axioms HGM.Monoid.base_triple_thin_families_from_manuscript
#print axioms HGM.Monoid.FiniteOrderDef.least_antiperiod_ge_two
#print axioms HGM.Monoid.FiniteOrderDef.evenFiniteOrderPositive_iff_cert
#print axioms HGM.Monoid.FiniteOrderDef.elementary_oddFiniteOrderCert_separated

-- Part III (Dwork)
#print axioms HGM.Dwork.theorem_F_odd
#print axioms HGM.Dwork.theorem_F_even
#print axioms HGM.Dwork.theorem_G_odd
#print axioms HGM.Dwork.theorem_G_even
#print axioms HGM.Dwork.proposition_H_domination
#print axioms HGM.Dwork.dwork_higher_lifts_thin
#print axioms HGM.Dwork.AngleConfig.betaForm_signature
#print axioms HGM.Dwork.AngleConfig.sigma_unique
#print axioms HGM.Dwork.AngleConfig.Sp2Sigma.symplecticGroupEquiv
#print axioms HGM.Dwork.AngleConfig.lambdaTheta_unique_of_unipotent
#print axioms HGM.Dwork.AngleConfig.spectralFlagU_inter_ker_AminusI_pow
#print axioms HGM.Dwork.AngleConfig.spectralFlagE_inter_ker_AminusI_pow
#print axioms HGM.Dwork.AngleConfig.AminusI_pow_top_apply_e0
#print axioms HGM.Dwork.AngleConfig.flagChamber_extreme_rays

-- Part II (Lorentzian)
#print axioms HGM.Lorentzian.theorem_D_seven_families
#print axioms HGM.Lorentzian.theorem_E_eight_families
#print axioms HGM.Lorentzian.UniformADEEngine.uniform_ade_universal
#print axioms HGM.Lorentzian.SeparatorCases.separator_49_thin
#print axioms HGM.Lorentzian.CongruenceBarrier.congruence_barrier_A1_1_1_4_B2_12
#print axioms HGM.Lorentzian.CongruenceBarrier.congruence_barrier_A1_1_1_3_B2_12
#print axioms HGM.Lorentzian.CongruenceBarrier.congruence_barrier_M2_3_5
#print axioms HGM.Lorentzian.CongruenceBarrier.congruence_barrier_A1_18_B2_3_12
#print axioms HGM.Lorentzian.PolyhedralBarrier.thin_A1_1_1_3_12_B2_30
#print axioms HGM.Lorentzian.PolyhedralBarrier.thin_A1_1_1_9_B2_24
#print axioms HGM.Lorentzian.PolyhedralBarrier.thin_A1_1_1_9_B2_20
#print axioms HGM.Lorentzian.PolyhedralBarrier.thin_A1_1_1_7_B2_30
#print axioms HGM.Lorentzian.PolyhedralCertificates.A1_1_1_7_B2_24_cert_proved
#print axioms HGM.Lorentzian.PolyhedralCertificates.A1_1_1_7_B2_20_cert_proved
#print axioms HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15_cert_proved
#print axioms HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_cert_proved
#print axioms HGM.Lorentzian.PolyhedralBarrier.polyhedral_deg9_eight_thin
#print axioms HGM.Lorentzian.CuspReflectionData.doubled_E8_cusp
#print axioms HGM.Lorentzian.CuspReflectionData.cartan_path_25_thin
#print axioms HGM.Core.HoroballCusp.HoroballCert.cusp_sup_reflections_index_eq_zero
#print axioms HGM.Lorentzian.lorentzian_complex_pair_primitive
#print axioms HGM.Lorentzian.lorentzian_no_complex_block_system
#print axioms HGM.Lorentzian.scalar_shift_rigidity
#print axioms HGM.Lorentzian.McKeeSmyth.mcKeeSmythExhaustive_proved
#print axioms HGM.Lorentzian.PoincarePolyhedron.epsteinPetronioPoincare_proved
#print axioms HGM.Lorentzian.PoincarePolyhedron.epsteinPetronioPoincareCore_proved
#print axioms HGM.Lorentzian.PoincareCertificates.A1_1_1_3_5_B2_30_cert_core_proved
#print axioms HGM.Lorentzian.PoincareBarrier.poincare_A1_1_1_3_5_B2_30_thin
#print axioms HGM.Lorentzian.theorem_D_universal
#print axioms HGM.Lorentzian.theorem_D_raw_integral_companions
#print axioms HGM.Lorentzian.theorem_D_complete_lorentzian
-- Additional Part II supporting theorems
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

-- Programmatic transitive type-closure premise check for universal Part II headline theorems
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

-- Exhaustive environment-wide axiom check across every declaration in `HGM.*`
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
    throwError m!"Non-standard axioms detected in HGM closure: {forbidden}"
  let projectModules := env.header.modules.toList.filterMap fun m =>
    if (`HGM).isPrefixOf m.module then some m.module else none
  logInfo m!"VERIFY PASS: {projectModules.length} HGM modules, {names.length} declarations, axioms = {state.axioms.toList}"

-- Verify every Blueprint `\lean{...}` declaration listed in `blueprint/lean_decls` exists in `env`
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let path : System.FilePath := "blueprint/lean_decls"
  if !(← path.pathExists) then
    throwError m!"Missing {path}: refusing to skip Blueprint declaration audit"
  let content ← IO.FS.readFile path
  let declStrings := ((content.splitOn "\n").map (fun s => s.trimAscii.toString)).filter (!·.isEmpty)
  if declStrings.isEmpty then
    throwError m!"Empty {path}: refusing a vacuous Blueprint declaration audit"
  let mut missing : List String := []
  let mut seen : NameSet := {}
  for s in declStrings do
    let n := (s.splitOn ".").foldl (fun acc part => Name.str acc part) Name.anonymous
    if !seen.contains n then
      seen := seen.insert n
      if (env.find? n).isNone then
        missing := s :: missing
  if !missing.isEmpty then
    throwError m!"Missing Blueprint declarations in compiled Lean environment ({missing.length}): {missing.reverse}"
  logInfo m!"BLUEPRINT AUDIT PASS: {seen.size} unique declarations from {path} verified in compiled Lean environment"
