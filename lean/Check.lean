import Lean

/-!
`lake exe check Problems.<Module>`

Loads the compiled `Solution` module of one problem and checks, on the environment
itself (not on source text):

* `statement` exists, is a plain definition and has type `Prop`;
* `solution` exists and is a theorem;
* for kinds "proved" / "disproved" (read from `problem.json`), the type of `solution`
  is exactly `statement` / `¬ statement`;
* every axiom `solution` depends on is one of `propext`, `Classical.choice`, `Quot.sound`.
-/

open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- All axioms reachable from a constant, by walking types and values. -/
partial def collectAxioms (env : Environment) (n : Name) : StateM (NameSet × Array Name) Unit := do
  if (← get).1.contains n then return
  modify fun (seen, ax) => (seen.insert n, ax)
  let some ci := env.find? n | return
  let visit (e : Expr) : StateM (NameSet × Array Name) Unit := do
    for c in e.getUsedConstants do collectAxioms env c
  visit ci.type
  match ci with
  | .axiomInfo _ => modify fun (seen, ax) => (seen, ax.push n)
  | .defnInfo v => visit v.value
  | .thmInfo v => visit v.value
  | .opaqueInfo v => visit v.value
  | .inductInfo v => for c in v.ctors do collectAxioms env c
  | .ctorInfo v => collectAxioms env v.induct
  | .recInfo v => for c in v.all do collectAxioms env c
  | .quotInfo _ => pure ()

def fail (msg : String) : IO UInt32 := do
  IO.eprintln s!"FAIL: {msg}"
  return 1

def readKind (dir : System.FilePath) : IO String := do
  let txt ← IO.FS.readFile (dir / "problem.json")
  match Json.parse txt with
  | .error e => throw <| IO.userError s!"problem.json is not valid JSON: {e}"
  | .ok j =>
    match j.getObjValAs? String "kind" with
    | .ok k => return k
    | .error _ => throw <| IO.userError "problem.json has no \"kind\""

unsafe def main (args : List String) : IO UInt32 := do
  let [modStr] := args | fail "usage: lake exe check Problems.<Module>"
  let mod := modStr.toName
  let dir : System.FilePath := System.FilePath.mk ("/".intercalate (modStr.splitOn "."))
  let kind ← readKind dir
  unless ["proved", "disproved", "partial"].contains kind do
    return (← fail s!"unknown kind \"{kind}\" in problem.json")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod ++ `Solution }] {} (trustLevel := 0)
  let stmtName := mod ++ `statement
  let solName := mod ++ `solution
  let some stmt := env.find? stmtName | fail s!"{stmtName} not found"
  let some sol := env.find? solName | fail s!"{solName} not found"
  match stmt with
  | .defnInfo v =>
    unless v.type == .sort .zero do return (← fail s!"{stmtName} must have type Prop")
    unless v.levelParams.isEmpty do return (← fail s!"{stmtName} must not be universe polymorphic")
  | _ => return (← fail s!"{stmtName} must be a `def`")
  let .thmInfo solInfo := sol | fail s!"{solName} must be a `theorem`"
  let stmtExpr : Expr := .const stmtName []
  let ty := solInfo.type.consumeMData
  if kind == "proved" then
    unless ty == stmtExpr do return (← fail s!"kind is \"proved\" but the type of {solName} is not `statement`")
  if kind == "disproved" then
    unless ty == mkApp (.const ``Not []) stmtExpr do
      return (← fail s!"kind is \"disproved\" but the type of {solName} is not `¬ statement`")
  let ((), (_, axioms)) := (collectAxioms env solName).run ({}, #[])
  let extra := axioms.filter (!allowedAxioms.contains ·)
  unless extra.isEmpty do
    return (← fail s!"{solName} depends on axioms that are not allowed: {extra.toList}")
  IO.println s!"OK: {solName} ({kind}); axioms: {axioms.toList}"
  return 0
