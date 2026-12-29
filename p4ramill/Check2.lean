import Imscribing.Cosmology.FineStructureDerivation

/-! Audit: run with `lake env lean Check.lean > check.txt 2>&1` -/

open Lean Elab Command

set_option pp.numericTypes true
set_option pp.deepTerms true
set_option pp.maxSteps 100000

def auditTargets : List String :=
  [ "dim_selection_unique", "unique_k_d_b_from_axioms",
    "alphaInvReentry_fixed_point", "alphaInvReentry_real_bounds",
    "alphaInvWyler_pow_four", "alphaInvWyler_real_bounds",
    "loopMapHD_exists_unique_fixed_point",
    "codata_and_loop_residual_values", "spectral_l3_codata_certificates",
    "dressed_proton_electron_window", "higgs_regime_windows",
    "os1_covariance_limit", "os2_reflection_positivity_limit",
    "os3_permutation_limit", "os4_exponential_clustering",
    "rg_reaches_strong_coupling", "multiscale_gap_persistence_nat" ]

def isProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`Imscribing).isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

/-- Project constants reachable from `n` through types and definition bodies
(theorem proofs are not followed). -/
partial def collect (env : Environment) (seen : NameSet) (n : Name) : NameSet :=
  if seen.contains n || !isProject env n then seen else
  match env.find? n with
  | none => seen
  | some ci =>
    let used := ci.type.getUsedConstants
    let used := match ci with
      | .defnInfo d => used ++ d.value.getUsedConstants
      | .inductInfo i => used ++ i.ctors.toArray
      | _ => used
    used.foldl (collect env) (seen.insert n)

elab "#audit" : command => do
  let env ← getEnv
  let ns := `Imscribing.Derivations.FineStructure
  let mut seen : NameSet := {}
  logInfo "===== THEOREM STATEMENTS ====="
  for s in auditTargets do
    let n := Name.str ns s
    match env.find? n with
    | none => logWarning m!"not found: {n}"
    | some ci =>
      logInfo m!"theorem {n} :\n  {ci.type}"
      seen := collect env seen n
  logInfo "===== DEFINITIONS THEY DEPEND ON ====="
  for n in seen.toList do
    if n.isInternalDetail then continue
    match env.find? n with
    | some (.defnInfo d) => logInfo m!"def {n} :\n  {d.type}\n:=\n  {d.value}"
    | some (.inductInfo i) => logInfo m!"inductive {n} : {i.type}"
    | some (.ctorInfo c) => logInfo m!"constructor {n} : {c.type}"
    | some (.opaqueInfo o) => logInfo m!"opaque {n} : {o.type}"
    | _ => pure ()
  logInfo "===== AXIOMS DECLARED IN IMPORTED PROJECT MODULES ====="
  let axs := env.constants.fold (init := #[]) fun acc n ci =>
    match ci with
    | .axiomInfo _ => if isProject env n then acc.push n else acc
    | _ => acc
  logInfo m!"{axs.size} found: {axs.toList}"

#audit
