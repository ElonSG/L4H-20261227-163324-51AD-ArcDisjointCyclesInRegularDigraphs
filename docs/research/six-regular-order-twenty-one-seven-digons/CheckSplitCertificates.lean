import Std.Tactic.BVDecide.LRAT

open Std.Sat
open Std.Tactic.BVDecide

private def fields (line : String) : List String :=
  (line.splitOn " ").filter (· != "")

private def natural (token : String) : IO Nat :=
  match token.toNat? with
  | some number => pure number
  | none => throw (IO.userError s!"Expected a natural number, got '{token}'")

private def parseClause (variables : Nat) (line : String) : IO (CNF.Clause Nat) := do
  let some ("0", literals) := (fields line).getLast? |>.map (fun last =>
    (last, (fields line).dropLast))
    | throw (IO.userError "Clause lacks a terminating zero")
  let literals ← literals.mapM fun token => do
    let some value := token.toInt?
      | throw (IO.userError s!"Expected a literal, got '{token}'")
    let identifier := value.natAbs
    if identifier == 0 || identifier > variables then
      throw (IO.userError s!"Literal variable {identifier} is outside 1 through {variables}")
    return (identifier - 1, value > 0)
  return CNF.Clause.ofLiterals literals

private def loadCNF (path : System.FilePath) : IO (CNF Nat) := do
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let nonempty := lines.filter (fun line => !line.isEmpty)
  let header :: clauseLines := nonempty
    | throw (IO.userError "Missing DIMACS header")
  let ["p", "cnf", variableToken, clauseToken] := fields header
    | throw (IO.userError "Invalid DIMACS header")
  let variableCount ← natural variableToken
  let clauseCount ← natural clauseToken
  if clauseLines.length != clauseCount then
    throw (IO.userError "DIMACS clause count does not match the header")
  return ⟨(← clauseLines.mapM (parseClause variableCount)).toArray⟩

def main (args : List String) : IO Unit := do
  let [cnf, proof] := args
    | throw (IO.userError "Usage: check-split-certificates INPUT.cnf CERTIFICATE.lrat")
  let formula ← loadCNF cnf
  let actions ← LRAT.loadLRATProof proof
  if !(LRAT.check actions formula) then
    throw (IO.userError s!"LRAT certificate failed for {cnf}")
  IO.println s!"{formula.clauses.size}\t{actions.size}\tverified"
