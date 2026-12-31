import Lean
import Imscribing.Paraconsistent.PrimaLogicaSICConstruction
import Imscribing.Millennium.SIC_D12_Embedding

open Lean Elab Command

/-- Lists the constants named directly in a declaration's statement and body. -/
elab "#uses " n:ident : command => liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let info ← getConstInfo name
  let body := (info.value?.map Expr.getUsedConstants).getD #[]
  logInfo m!"{name}\n  statement uses: {info.type.getUsedConstants.toList}\n  body uses: {body.toList}"

/-- Follows every dependency of a declaration and reports those from the crystal file. -/
elab "#crystal_in " n:ident : command => liftTermElabM do
  let root ← realizeGlobalConstNoOverloadWithInfo n
  let env ← getEnv
  let some crystal := env.getModuleIdx? `Imscribing.Paraconsistent.PrimaLogicaSICConstruction
    | throwError "crystal module not found"
  let mut todo : Array Name := #[root]
  let mut seen : NameSet := {}
  let mut hits : Array Name := #[]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if env.getModuleIdxFor? c == some crystal then hits := hits.push c
    if let some info := env.find? c then
      todo := todo ++ info.type.getUsedConstants
      if let some v := info.value? then todo := todo ++ v.getUsedConstants
  logInfo m!"{root} depends on {hits.size} crystal declarations: {hits.toList}"

/- 1. The four windings -/
#check @Imscribing.PrimaLogica.SICConstruction.wind_four_from_any
#uses Imscribing.PrimaLogica.SICConstruction.wind_four_from_any
#check @Imscribing.PrimaLogica.SICConstruction.work_le_four
#check @Imscribing.PrimaLogica.SICConstruction.mu_delta
#check @Imscribing.PrimaLogica.SICConstruction.delta_mu_not_id

/- 2. What forces twelve? -/
#check @Imscribing.PrimaLogica.SICConstruction.dual_lattice_forces_d12
#uses Imscribing.PrimaLogica.SICConstruction.dual_lattice_forces_d12

/- 3. The SIC theorem and its definition -/
#print Millennium.SIC_POVM_Stark.IsSICPOVM
#check @SIC.D12.Embedding.d12_sic_exists
#check @SIC.D12.Embedding.crystal_forces_d12_sic
#uses SIC.D12.Embedding.crystal_forces_d12_sic

/- 4. Does the SIC proof rest on the crystal? -/
#crystal_in SIC.D12.Embedding.d12_sic_exists
#crystal_in SIC.D12.Embedding.crystal_forces_d12_sic

/- 5. The crystal-wired capstone theorems -/
#check @SIC.D12.Embedding.crystal_sic_exists
#crystal_in SIC.D12.Embedding.crystal_sic_exists
#check @SIC.D12.Embedding.crystal_dimension_forced
#crystal_in SIC.D12.Embedding.crystal_dimension_forced
#check @SIC.D12.Embedding.crystal_census_d12
#crystal_in SIC.D12.Embedding.crystal_census_d12
#check @SIC.D12.Embedding.crystal_substrate_inherited
#crystal_in SIC.D12.Embedding.crystal_substrate_inherited
