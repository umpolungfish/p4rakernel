import Lean
import Imscribing.Millennium.BSD_Resolution

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targetMod := `Imscribing.Millennium.BSD_Resolution
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let entries := env.constants.fold (fun acc name ci =>
    match env.getModuleIdxFor? name with
    | some idx =>
      let modName := env.header.moduleNames[idx.toNat]!
      if modName == targetMod || modName.getRoot == `Imscribing then
        (modName, name, ci) :: acc
      else acc
    | none => acc) ([] : List (Name × Name × ConstantInfo))

  let targetDecls := entries.filter (fun (m, _, _) => m == targetMod)
  logInfo m!"{targetMod}: {targetDecls.length} declarations; Imscribing closure: {entries.length}"

  for (modName, name, ci) in entries do
    match ci with
    | .axiomInfo _ => logInfo m!"[AXIOM] {modName} :: {name} : {ci.type}"
    | .opaqueInfo _ => logInfo m!"[OPAQUE] {modName} :: {name} : {ci.type}"
    | _ => pure ()

  for (_, name, ci) in targetDecls do
    match ci with
    | .thmInfo _ =>
      let axs ← liftCoreM <| collectAxioms name
      let nonStd := axs.toList.filter (!allowed.contains ·)
      if !nonStd.isEmpty then
        logInfo m!"[NON-STD AXIOMS] {name}: {nonStd}"
      logInfo m!"[THM] {name} : {ci.type}"
    | .defnInfo _ =>
      let axs ← liftCoreM <| collectAxioms name
      let nonStd := axs.toList.filter (!allowed.contains ·)
      if !nonStd.isEmpty then
        logInfo m!"[NON-STD AXIOMS] {name}: {nonStd}"
    | _ => pure ()

-- BEGIN_AUDIT_BSD_AXIOM_SCAN
#print axioms Imscribing.Millennium.BSDResolution.bsd_master_closure
#print axioms Imscribing.Millennium.BSDResolution.bsd_ellipticRank_eq_analyticOrderAtOne
#print axioms Imscribing.Millennium.BSDResolution.bsd_closure_arithmeticRank_eq_ellipticRank
#print axioms Imscribing.Millennium.BSDResolution.bsd_rank_equals_ord_vanishing_of_witness
#print axioms Imscribing.Millennium.BSDResolution.bsd_leading_coefficient_identity

section AuditBSDPerDecl
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let targetMod : Name := `Imscribing.Millennium.BSD_Resolution
  let isStd (ax : Name) : Bool :=
    ax == `propext || ax == `Classical.choice || ax == `Quot.sound
  let candidates : Array Name := env.constants.fold (init := #[]) fun acc name cinfo =>
    let inTarget := env.getModuleFor? name == some targetMod
    if inTarget && !name.isInternal && !(cinfo matches .ctorInfo _ || cinfo matches .recInfo _) then
      acc.push name
    else
      acc
  let sorted := candidates.qsort (·.toString < ·.toString)
  for name in sorted do
    let axs ← liftCoreM (Lean.collectAxioms name)
    let nonStd := axs.filter (!isStd ·)
    if !nonStd.isEmpty then
      logInfo m!"[AXIOMS] {name} => {nonStd.toList}"
end AuditBSDPerDecl
-- END_AUDIT_BSD_AXIOM_SCAN
