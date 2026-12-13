import VCSimpler
import Lean
/-!
Run with `lake env lean scripts/ProofSize.lean` after `lake build`.
Set PAIRS_FIRST=1 to count the stopping tests before the Scott results.
Set PROCESS_FIRST=1 for the independent process count before the spectrum.
Follow constants in theorem types and proofs through local modules only.
Count each (module, line) once, including lines inside declaration ranges.
Generated declarations without ranges still contribute their dependencies.
-/

open Lean

#print axioms VCSimpler.finite_profile_spectrum
#print axioms VCSimpler.not_vaughtConjecture
#print axioms VCSimpler.Reading.occurs_iff_cap
#print axioms VCSimpler.Reading.successor_offset
#print axioms VCSimpler.Reading.reaches_succ_iff
#print axioms VCSimpler.Reading.peak_iff_stamp
#print axioms VCSimpler.Reading.reaches_succ_iff_peaks
#print axioms VCSimpler.Chart.mutual_of_grade_flat
#print axioms VCSimpler.Scott.ranks_of_potential
#print axioms VCSimpler.Scott.process_iff_internal
#print axioms VCSimpler.Scott.process_count
#print axioms VCSimpler.Scott.internal_count
#print axioms VCSimpler.Scott.successor_count

#print axioms VCSimpler.Reading.Receiver.age
#print axioms VCSimpler.Reading.Receiver.occurs_one_iff
#print axioms VCSimpler.Reading.levelLE_iff
#print axioms VCSimpler.Reading.stable_iff_generic
#print axioms VCSimpler.Scott.rank_ge_cut_iff
#print axioms VCSimpler.Scott.rank_at_limit
#print axioms VCSimpler.Scott.internal_iff_no_top
#print axioms VCSimpler.Scott.processEquiv
#print axioms VCSimpler.Scott.internal_iff_code_zero

#print axioms VCSimpler.Reading.depth_iff_match_at_limit
#print axioms VCSimpler.Reading.levelLE_below
#print axioms VCSimpler.Scott.rank_eq_cut_iff

#print axioms VCSimpler.Reading.resolved_offset
#print axioms VCSimpler.Reading.resolved_receives
#print axioms VCSimpler.Reading.probe_iff_limiting
#print axioms VCSimpler.Reading.peak_iff_limiting
#print axioms VCSimpler.Reading.single_test
#print axioms VCSimpler.Chart.one_point_test
#print axioms VCSimpler.Reading.Receiver.occurs_iff
#print axioms VCSimpler.Reading.Lawful.card_le
#print axioms VCSimpler.Reading.Reaches.card_eq
#print axioms VCSimpler.Reading.Reaches.last_any
#print axioms VCSimpler.Scott.process_lt_second
#print axioms VCSimpler.Reading.potential_iff_lists
#print axioms VCSimpler.Reading.potential_iff_description
#print axioms VCSimpler.Scott.countable_at_rank
#print axioms VCSimpler.Scott.cut_count
#print axioms VCSimpler.Scott.all_processes_count

#print axioms VCSimpler.Reading.lists_equal
#print axioms VCSimpler.Reading.transfer_one
#print axioms VCSimpler.Reading.terminal_stable
#print axioms VCSimpler.Scott.initial_iff
#print axioms VCSimpler.Scott.segments_count

run_cmd do
  let e ← getEnv
  let mut seen : NameSet := {}
  let mut lines : Std.HashSet (Name × Nat) := {}
  let scott := [``VCSimpler.Scott.process_count, ``VCSimpler.Scott.internal_count,
    ``VCSimpler.Scott.successor_count]
  let tests := [``VCSimpler.Reading.reaches_succ_iff, ``VCSimpler.Reading.reaches_succ_iff_peaks,
    ``VCSimpler.Reading.peak_iff_stamp]
  let groups := [("Scott counts", scott), ("stopping tests", tests)]
  let rest := if (← IO.getEnv "PAIRS_FIRST") == some "1" then groups.reverse else groups
  let more := [("rooted occurrence and cut comparisons",
      [``VCSimpler.Reading.Receiver.occurs_one_iff, ``VCSimpler.Reading.levelLE_iff,
       ``VCSimpler.Reading.depth_iff_match_at_limit, ``VCSimpler.Reading.levelLE_below,
       ``VCSimpler.Scott.rank_eq_cut_iff]),
    ("all finite requests", [``VCSimpler.Reading.Receiver.occurs_iff, ``VCSimpler.Reading.single_test,
      ``VCSimpler.Reading.resolved_receives]),
    ("size, descriptions and counts", [``VCSimpler.Reading.Reaches.card_eq,
      ``VCSimpler.Reading.potential_iff_description, ``VCSimpler.Reading.potential_iff_lists,
      ``VCSimpler.Scott.process_lt_second, ``VCSimpler.Scott.cut_count, ``VCSimpler.Scott.all_processes_count,
      ``VCSimpler.Scott.initial_iff, ``VCSimpler.Scott.segments_count])]
  let main := ("spectrum", [``VCSimpler.finite_profile_spectrum]) :: rest ++ more
  let tasks := if (← IO.getEnv "PROCESS_FIRST") == some "1"
    then ("process count", [``VCSimpler.Scott.process_count]) :: main else main
  for (title, roots) in tasks do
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
