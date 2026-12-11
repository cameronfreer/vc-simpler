import VCSimpler
import Lean
/-!
Run with `lake env lean scripts/ProofSize.lean` after `lake build`.
Follow constants in the theorem's type and proof through local modules only.
Count each (module, line) once, including lines inside declaration ranges.
Generated declarations without ranges still contribute their dependencies.
-/

open Lean

#print axioms VCSimpler.finite_profile_spectrum
#print axioms VCSimpler.not_vaughtConjecture

run_cmd do
  let e ← getEnv
  let mut seen : NameSet := {}
  let mut todo := [``VCSimpler.finite_profile_spectrum]
  let mut lines : Std.HashSet (Name × Nat) := {}
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let some midx := e.getModuleIdxFor? c | continue
    let file := e.header.moduleNames[midx.toNat]!
    if !(`VCSimpler).isPrefixOf file then continue
    let some ci := e.find? c | continue
    todo := ci.getUsedConstantsAsSet.toList ++ todo
    if let some rs ← findDeclarationRanges? c then
      for i in [rs.range.pos.line:rs.range.endPos.line + 1] do
        lines := lines.insert (file, i)
  logInfo m!"Reachable local lines: {lines.size}"
