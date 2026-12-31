import Lean
import Lean.Replay

open Lean

namespace ReplayKernel

structure Context where
  newConstants : Std.HashMap Name ConstantInfo
  opts : Options

structure State where
  env : Environment
  remaining : NameSet := {}
  pending : NameSet := {}
  postponedConstructors : NameSet := {}
  postponedRecursors : NameSet := {}

abbrev M := ReaderT Context <| StateRefT State IO

def isTodo (name : Name) : M Bool := do
  let r := (← get).remaining
  if r.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  else
    return false

def throwKernelException (ex : KernelException) : M Unit := do
  let ctx := { fileName := "", options := (← read).opts, fileMap := default }
  let state := { env := (← get).env }
  Prod.fst <$> (Lean.Core.CoreM.toIO · ctx state) do Lean.throwKernelException ex

def addDecl (name : Name) (d : Declaration) : M Unit := do
  let opts := (← read).opts
  match (← get).env.addDecl opts d with
  | .ok env => modify fun s => { s with env := env }
  | .error ex =>
    try
      throwKernelException ex
    catch e =>
      throw <| IO.userError s!"Kernel error on `{name}`: {e}"

mutual
partial def replayConstant (name : Name) : M Unit := do
  if ← isTodo name then
    let some ci := (← read).newConstants[name]? | unreachable!
    replayConstants ci.getUsedConstantsAsSet
    if (← get).pending.contains name then
      match ci with
      | .defnInfo   info => addDecl name (Declaration.defnDecl   info)
      | .thmInfo    info => addDecl name (Declaration.thmDecl    info)
      | .axiomInfo  info => addDecl name (Declaration.axiomDecl  info)
      | .opaqueInfo info => addDecl name (Declaration.opaqueDecl info)
      | .inductInfo info =>
        let lparams := info.levelParams
        let nparams := info.numParams
        let all ← info.all.mapM fun n => do pure ((← read).newConstants[n]!)
        for o in all do
          modify fun s =>
            { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
        let ctorInfo ← all.mapM fun ci => do
          pure (ci, ← ci.inductiveVal!.ctors.mapM fun n => do pure ((← read).newConstants[n]!))
        for (_, ctors) in ctorInfo do
          for ctor in ctors do
            replayConstants ctor.getUsedConstantsAsSet
        let types : List InductiveType := ctorInfo.map fun ⟨ci, ctors⟩ =>
          { name := ci.name
            type := ci.type
            ctors := ctors.map fun ci => { name := ci.name, type := ci.type } }
        addDecl name (Declaration.inductDecl lparams nparams types false)
      | .ctorInfo info =>
        modify fun s => { s with postponedConstructors := s.postponedConstructors.insert info.name }
      | .recInfo info =>
        modify fun s => { s with postponedRecursors := s.postponedRecursors.insert info.name }
      | .quotInfo _ =>
        addDecl name (Declaration.quotDecl)
      modify fun s => { s with pending := s.pending.erase name }

partial def replayConstants (names : NameSet) : M Unit := do
  for n in names do replayConstant n
end

def checkPostponedConstructors : M Unit := do
  for ctor in (← get).postponedConstructors do
    match (← get).env.constants.find? ctor, (← read).newConstants[ctor]? with
    | some (.ctorInfo info), some (.ctorInfo info') =>
      if !(info == info') then throw <| IO.userError s!"Invalid constructor {ctor}"
    | _, _ => throw <| IO.userError s!"No such constructor {ctor}"

def checkPostponedRecursors : M Unit := do
  for ctor in (← get).postponedRecursors do
    match (← get).env.constants.find? ctor, (← read).newConstants[ctor]? with
    | some (.recInfo info), some (.recInfo info') =>
      if !(info == info') then throw <| IO.userError s!"Invalid recursor {ctor}"
    | _, _ => throw <| IO.userError s!"No such recursor {ctor}"

def replay (newConstants : Std.HashMap Name ConstantInfo) (env : Environment) (opts : Options) : IO Environment := do
  let mut remaining : NameSet := ∅
  for (n, ci) in newConstants.toList do
    if !ci.isUnsafe && !ci.isPartial then
      remaining := remaining.insert n
  let (_, s) ← StateRefT'.run (s := { env, remaining }) do
    ReaderT.run (r := { newConstants, opts }) do
      for n in remaining do
        replayConstant n
      checkPostponedConstructors
      checkPostponedRecursors
  return s.env

end ReplayKernel

def isProjectModule (mName : Name) : Bool :=
  mName == `CollatzResearch || (`CollatzResearch).isPrefixOf mName ||
  mName == `MainResults || mName == `CollatzBenchmarks ||
  (`Benchmarks).isPrefixOf mName

def countConsts (env : Environment) : Nat :=
  env.constants.fold (fun acc _ _ => acc + 1) 0

structure ParsedArgs where
  extraDirs : Array System.FilePath := #[]
  strictVerbatim : Bool := false
  modules : Array String := #[]

partial def parseArgs (args : List String) (acc : ParsedArgs := {}) : IO ParsedArgs := do
  match args with
  | [] => pure acc
  | "--strict-verbatim" :: rest =>
    parseArgs rest { acc with strictVerbatim := true }
  | "--extra-olean-dir" :: dir :: rest =>
    parseArgs rest { acc with extraDirs := acc.extraDirs.push dir }
  | "--extra-olean-dir" :: [] =>
    throw <| IO.userError "Missing argument for --extra-olean-dir"
  | arg :: rest =>
    parseArgs rest { acc with modules := acc.modules.push arg }

def main (args : List String) : IO UInt32 := do
  let parsed ← parseArgs args
  initSearchPath (← findSysroot)
  for d in parsed.extraDirs do
    searchPathRef.modify fun sp => d :: sp
  let mods := if parsed.modules.isEmpty then #["MainResults"] else parsed.modules
  let impArr : Array Import := mods.map fun s => { module := s.toName }
  let stdout ← IO.getStdout
  let t0 ← IO.monoMsNow
  let env ← importModules impArr {} 0
  let t1 ← IO.monoMsNow
  stdout.putStrLn s!"IMPORT|modules={env.header.moduleNames.size}|import_ms={t1 - t0}"
  stdout.flush

  let opts := Options.empty.setNat `maxHeartbeats 0
  let mut replayed ← mkEmptyEnvironment
  let mut projMods := 0
  let mut projTotalConsts := 0
  let mut projSafeConsts := 0
  let mut projUnsafePartial := 0
  let mut projAxioms : Array Name := #[]
  let mut projOpaques : Array Name := #[]
  let mut projHeadlinesChecked := 0

  for h : modIdx in [0:env.header.moduleData.size] do
    let mName := env.header.moduleNames[modIdx]!
    let mData := env.header.moduleData[modIdx]'h.upper
    let mut modMap : Std.HashMap Name ConstantInfo := {}
    let mut modSafe := 0
    let mut modUnsafePartial := 0
    let mut modAxioms := 0
    let mut modOpaques := 0
    let isProj := isProjectModule mName
    for ci in mData.constants do
      if !replayed.constants.contains ci.name then
        modMap := modMap.insert ci.name ci
        if !ci.isUnsafe && !ci.isPartial then
          modSafe := modSafe + 1
        else
          modUnsafePartial := modUnsafePartial + 1
        if isProj then
          match ci with
          | .axiomInfo ai =>
            if !ai.isUnsafe then
              modAxioms := modAxioms + 1
              projAxioms := projAxioms.push ci.name
          | .opaqueInfo oi =>
            if !oi.isUnsafe then
              modOpaques := modOpaques + 1
              projOpaques := projOpaques.push ci.name
          | _ => pure ()
    let mt0 ← IO.monoMsNow
    if parsed.strictVerbatim then
      replayed ← Lean.Environment.replay modMap replayed
    else
      replayed ← ReplayKernel.replay modMap replayed opts
    let mt1 ← IO.monoMsNow
    if isProj then
      projMods := projMods + 1
      projTotalConsts := projTotalConsts + modMap.size
      projSafeConsts := projSafeConsts + modSafe
      projUnsafePartial := projUnsafePartial + modUnsafePartial
      if mName == `MainResults then
        for ci in mData.constants do
          if ci.name.toString.startsWith "MainResults.main_" then
            if replayed.constants.contains ci.name then
              projHeadlinesChecked := projHeadlinesChecked + 1
            else
              throw <| IO.userError s!"Headline theorem {ci.name} missing from replayed environment"
      stdout.putStrLn s!"MODULE|{modIdx}|{mName}|total={modMap.size}|safe={modSafe}|unsafe_partial={modUnsafePartial}|axioms={modAxioms}|opaques={modOpaques}|ms={mt1 - mt0}"
      stdout.flush

  let t2 ← IO.monoMsNow
  let totalReplayed := countConsts replayed
  if !projAxioms.isEmpty then
    stdout.putStrLn s!"FAIL_AXIOMS|{projAxioms.toList}"
    stdout.flush
    return 2
  if !projOpaques.isEmpty then
    stdout.putStrLn s!"FAIL_OPAQUES|{projOpaques.toList}"
    stdout.flush
    return 3
  stdout.putStrLn s!"SUMMARY|total_modules={env.header.moduleNames.size}|project_modules={projMods}|replayed_total_safe={totalReplayed}|project_total_consts={projTotalConsts}|project_safe_replayed={projSafeConsts}|project_unsafe_partial_skipped={projUnsafePartial}|project_axioms={projAxioms.size}|project_opaques={projOpaques.size}|main_headlines_verified={projHeadlinesChecked}|replay_ms={t2 - t1}|strict_verbatim={parsed.strictVerbatim}"
  stdout.flush
  return 0
