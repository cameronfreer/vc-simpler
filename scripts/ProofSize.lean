import VCSimpler
import Lean
/-!
Run with `lake env lean scripts/ProofSize.lean` after `lake build`.
Set PAIRS_FIRST=1 to count the stopping tests before the Scott results.
Set PROCESS_FIRST=1 for the independent process count before the spectrum.
Set PROOF_FIRST to a fully qualified audited name to measure that result first.
The same list drives line counting and the standard-axiom check.
Follow constants in theorem types and proofs through local modules only.
Count each (module, line) once, including lines inside declaration ranges.
Generated declarations without ranges still contribute their dependencies.
-/

open Lean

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
      ``VCSimpler.Scott.initial_iff, ``VCSimpler.Scott.segments_count]),
    ("bounded extension lists", [``VCSimpler.Reading.Receiver.one_point_window,
      ``VCSimpler.Reading.Receiver.finite_window, ``VCSimpler.Reading.Receiver.fresh_one,
      ``VCSimpler.Reading.Receiver.fresh_finite, ``VCSimpler.Reading.above_question,
      ``VCSimpler.Reading.flat_question, ``VCSimpler.Reading.Receiver.only_flat_veto,
      ``VCSimpler.Reading.Receiver.bounded_list, ``VCSimpler.Generic.flat_bit_sharp,
      ``VCSimpler.Generic.exact_height]),
    ("Scott processes and rigid models", [
      ``VCSimpler.Scott.maximal_process_class, ``VCSimpler.Scott.maximal_rigid_process_class,
      ``VCSimpler.Scott.maximal_aleph_one, ``VCSimpler.Scott.many_maximal_rigid_classes,
      ``VCSimpler.Scott.process_rank_spectrum, ``VCSimpler.Scott.internal_rank_spectrum,
      ``VCSimpler.Scott.rank_le_iff_projection_injective, ``VCSimpler.Scott.processThrough_eq_iff,
      ``VCSimpler.Scott.count_processes, ``VCSimpler.Scott.maximal_process_family,
      ``VCSimpler.Scott.maximal_rigid_at_uncountable_limit,
      ``VCSimpler.Scott.maximal_every_class, ``VCSimpler.Scott.maximal_rigid_every_class]),
    ("remaining audited declarations", [
      ``VCSimpler.finite_profile_minimal,
      ``VCSimpler.not_vaughtConjecture,
      ``VCSimpler.Reading.occurs_iff_cap,
      ``VCSimpler.Reading.successor_offset,
      ``VCSimpler.Chart.mutual_of_grade_flat,
      ``VCSimpler.Scott.ranks_of_potential,
      ``VCSimpler.Scott.process_iff_internal,
      ``VCSimpler.Reading.Receiver.age,
      ``VCSimpler.Reading.stable_iff_generic,
      ``VCSimpler.Scott.rank_ge_cut_iff,
      ``VCSimpler.Scott.rank_at_limit,
      ``VCSimpler.Scott.internal_iff_no_top,
      ``VCSimpler.Scott.processEquiv,
      ``VCSimpler.Scott.internal_iff_code_zero,
      ``VCSimpler.Reading.resolved_offset,
      ``VCSimpler.Reading.probe_iff_limiting,
      ``VCSimpler.Reading.peak_iff_limiting,
      ``VCSimpler.Chart.one_point_test,
      ``VCSimpler.Reading.Lawful.card_le,
      ``VCSimpler.Reading.Reaches.last_any,
      ``VCSimpler.Scott.countable_at_rank,
      ``VCSimpler.Reading.lists_equal,
      ``VCSimpler.Reading.transfer_one,
      ``VCSimpler.Reading.terminal_stable])]
  let main := ("spectrum", [``VCSimpler.finite_profile_spectrum]) :: rest ++ more
  let audited := (main.flatMap Prod.snd).eraseDups
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  for target in audited do
    let axioms ← collectAxioms target
    logInfo m!"'{target}' depends on axioms: {axioms.toList}"
    unless axioms.all standard.contains do
      throwError "nonstandard axioms in {target}: {axioms.toList}"
  let mut tasks := if (← IO.getEnv "PROCESS_FIRST") == some "1"
    then ("process count", [``VCSimpler.Scott.process_count]) :: main else main
  if let some requested ← IO.getEnv "PROOF_FIRST" then
    let some decl := audited.find? (fun name => name.toString == requested)
      | throwError "unknown audit target {requested}"
    tasks := (requested, [decl]) :: tasks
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
