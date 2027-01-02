import Main

/-! Compare two existing lean4export files using the Comparator library.
No builds or source execution here. Run the external Nanoda check separately. -/

open Comparator

namespace PhysicsCAS.External

def readExport (path : System.FilePath) : IO Export.ExportedEnv := do
  let input ← IO.FS.Handle.mk path .read
  let env ← Export.parseStream (.ofHandle input)
  IO.println s!"Parsed {path.fileName.getD ""} · {env.constMap.size} constants"
  return env

def inspect (base : System.FilePath) : Comparator.M Unit := do
  let goals ← getTheoremNames
  let holes ← getDefinitionNames
  let permitted ← getLegalAxioms
  let primitive ← primitiveTargets
  let targets := (← builtinTargets) ++ goals ++ permitted ++ primitive ++ holes
  let names := base / "targets.txt"
  let cs := String.join (targets.toList.map (fun n => n.toString ++ "\n"))
  match ← IO.getEnv "REPLAY_PHASE" with
  | some "targets" => IO.FS.writeFile names cs
  | some "compare" =>
    unless (← IO.FS.readFile names) == cs do throw <| IO.userError "Target list changed"
    let challenge ← readExport (base / "challenge.ndjson")
    let solution ← readExport (base / "solution.ndjson")
    IO.ofExcept <| Comparator.compareAt challenge solution (goals ++ permitted) holes primitive
    IO.println "STATEMENTS_MATCH"
    IO.ofExcept <| Comparator.checkAxioms solution goals holes permitted
    IO.println "AXIOMS_ALLOWED"
    let some reason ← runBuiltinKernel solution | do
      IO.println "LEAN_REPLAY_ACCEPTED"
      return
    throw <| IO.userError reason
  | _ => throw <| IO.userError "Expected REPLAY_PHASE=targets or compare"

def verify : IO Unit := do
  let some root ← IO.getEnv "REPLAY_PATH" | throw <| IO.userError "Missing REPLAY_PATH"
  let base := System.FilePath.mk root
  let data ← IO.FS.readFile (base / "config.json")
  let cfg : Comparator.Config ← IO.ofExcept <| Lean.FromJson.fromJson? <| ← IO.ofExcept <| Lean.Json.parse data
  if cfg.theorem_names.isEmpty then throw <| IO.userError "Empty theorem list"
  Comparator.M.run (inspect base) cfg

#eval verify

end PhysicsCAS.External
