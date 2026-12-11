import VCSimpler
import Lean
/-!
Run with `lake env lean scripts/ProofSize.lean` after `lake build`.
Follow constants in theorem types and proofs through local modules only.
Count each (module, line) once, including lines inside declaration ranges.
Generated declarations without ranges still contribute their dependencies.
-/

open Lean

#print axioms VCSimpler.finite_profile_spectrum
#print axioms VCSimpler.not_vaughtConjecture
#print axioms VCSimpler.Chart.mutual_of_grade_flat
#print axioms VCSimpler.Scott.ranks_of_potential
#print axioms VCSimpler.Scott.process_iff_internal
#print axioms VCSimpler.Scott.process_count
#print axioms VCSimpler.Scott.internal_count
#print axioms VCSimpler.Scott.successor_count

run_cmd do
  let e ← getEnv
  let mut seen : NameSet := {}
  let mut lines : Std.HashSet (Name × Nat) := {}
  let scott := [``VCSimpler.Scott.process_count, ``VCSimpler.Scott.internal_count,
    ``VCSimpler.Scott.successor_count]
  for (title, roots) in [("spectrum", [``VCSimpler.finite_profile_spectrum]), ("Scott counts", scott)] do
    let before := lines.size
    let mut todo := roots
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
    logInfo m!"{title}: {lines.size - before} additional local lines ({lines.size} cumulative)"
