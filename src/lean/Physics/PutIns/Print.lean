import Lean
import Physics.PutIns

/-!
# Put-in dependency commands (`#print putins` and `#putin_users`)

**Records:** none
**Shows:**
- `#print putins <theorem>`: collects every constant from `Physics.PutIns` occurring transitively in the type or proof body of `<theorem>` across project modules.
- `#putin_users <putin>`: scans the loaded environment and lists every project theorem whose type or proof dependencies use `<putin>`.
**Does not show:**
- Meta commands only; prints nothing unless invoked in a Lean file and sees only modules imported in the current environment.
**Rests on:** none (mathematics only)
-/

namespace Physics.PutIns.Print

open Lean Elab Command

/-- Return the canonical `Physics.PutIns.<Name>` root if `n` belongs to `Physics.PutIns`
(excluding `Physics.PutIns.Print` and internal helper names). -/
private def putInRoot? (n : Name) : Option Name :=
  match n.toString.splitOn "." with
  | "Physics" :: "PutIns" :: x :: _ =>
      if x.isEmpty || x == "Print" || x.startsWith "_" then none
      else some (`Physics.PutIns ++ Name.mkSimple x)
  | _ => none

/-- Restrict traversal to project namespaces so Mathlib internals are skipped. -/
private def isProjectConst (n : Name) : Bool :=
  let r := n.getRoot
  r == `Physics || r == `Reached || r == `Laws || r == `Mixed || r == `TopDown || r == `Contrib ||
    r == `_private

private def constValue? : ConstantInfo → Option Expr
  | .thmInfo v => some v.value
  | .defnInfo v => some v.value
  | _ => none

private partial def collectPutIns (env : Environment) (c : Name) :
    StateM (NameSet × NameSet) Unit := do
  let (visited, found) ← get
  if visited.contains c then return
  set (visited.insert c, match putInRoot? c with | some p => found.insert p | none => found)
  if !isProjectConst c then return
  if let some info := env.find? c then
    for d in info.type.getUsedConstants do
      collectPutIns env d
    if let some val := constValue? info then
      for d in val.getUsedConstants do
        collectPutIns env d

private partial def memoPutIns (env : Environment) (c : Name)
    (memo : Std.HashMap Name NameSet) : NameSet × Std.HashMap Name NameSet :=
  if let some res := memo[c]? then
    (res, memo)
  else if let some p := putInRoot? c then
    let res := NameSet.empty.insert p
    (res, memo.insert c res)
  else if !isProjectConst c then
    (NameSet.empty, memo)
  else
    let memo := memo.insert c NameSet.empty
    let (acc, memo) := match env.find? c with
      | none => (NameSet.empty, memo)
      | some info =>
          let (acc1, memo1) := info.type.getUsedConstants.foldl
            (init := ((NameSet.empty, memo) : NameSet × Std.HashMap Name NameSet))
            fun (s, m) d =>
              let (sd, m') := memoPutIns env d m
              (sd.toList.foldl NameSet.insert s, m')
          match constValue? info with
          | none => (acc1, memo1)
          | some val =>
              val.getUsedConstants.foldl
                (init := (acc1, memo1))
                fun (s, m) d =>
                  let (sd, m') := memoPutIns env d m
                  (sd.toList.foldl NameSet.insert s, m')
    (acc, memo.insert c acc)

private def fmtNames (ns : List Name) : String :=
  ", ".intercalate (ns.map (·.toString))

/-- Print every `Physics.PutIns` hypothesis/constant used transitively by a theorem or definition. -/
syntax (name := printPutInsCmd) "#print " "putins " ident : command

@[command_elab printPutInsCmd]
def elabPrintPutIns : CommandElab
  | `(#print putins $id:ident) => do
      let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
      let env ← getEnv
      let (_, (_, found)) := (collectPutIns env declName).run (NameSet.empty, NameSet.empty)
      let sorted := found.toList.mergeSort (fun a b => a.toString < b.toString)
      if sorted.isEmpty then
        logInfo m!"'{declName}' does not depend on any put-in"
      else
        logInfo m!"'{declName}' depends on put-ins: [{fmtNames sorted}]"
  | _ => throwUnsupportedSyntax

private def resolvePutInIdent (id : Ident) : CommandElabM Name := do
  let env ← getEnv
  try
    let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    match putInRoot? declName with
    | some p => return p
    | none => throwError "'{declName}' is not a declaration in Physics.PutIns"
  catch _ =>
    let cand := `Physics.PutIns ++ id.getId
    if env.contains cand then
      match putInRoot? cand with
      | some p => return p
      | none => throwError "'{cand}' is not a declaration in Physics.PutIns"
    else
      throwError "unknown put-in '{id.getId}' (expected a declaration in Physics.PutIns)"

/-- List every loaded project theorem whose type or proof dependencies use the given put-in. -/
syntax (name := putInUsersCmd) "#putin_users " ident : command

@[command_elab putInUsersCmd]
def elabPutInUsers : CommandElab
  | `(#putin_users $id:ident) => do
      let target ← resolvePutInIdent id
      let env ← getEnv
      let thmNames : Array Name := env.constants.fold (init := #[]) fun acc name info =>
        match info with
        | .thmInfo _ =>
            if isProjectConst name && !name.isInternalDetail && (putInRoot? name).isNone then
              acc.push name
            else acc
        | _ => acc
      let (_, users) := thmNames.foldl (init := (({} : Std.HashMap Name NameSet), #[]))
        fun (memo, hits) name =>
          let (ps, memo') := memoPutIns env name memo
          if ps.contains target then (memo', hits.push name) else (memo', hits)
      let sorted := users.toList.mergeSort (fun a b => a.toString < b.toString)
      if sorted.isEmpty then
        logInfo m!"No loaded theorems depend on '{target}'"
      else
        logInfo m!"Theorems depending on '{target}' ({sorted.length}):\n  {"\n  ".intercalate (sorted.map (·.toString))}"
  | _ => throwUnsupportedSyntax

end Physics.PutIns.Print
