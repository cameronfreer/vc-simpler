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
    ("Scott ranks, countable copies and truncation", [
      ``VCSimpler.Scott.AtInternal.atRank_iff,
      ``VCSimpler.Scott.joint_rank_spectrum,
      ``VCSimpler.Scott.countable_representative_iff,
      ``VCSimpler.Scott.countable_rank_processes_card,
      ``VCSimpler.Scott.AllProcesses.rank_mk,
      ``VCSimpler.Scott.truncate_surjective,
      ``VCSimpler.Scott.truncate_eq_iff,
      ``VCSimpler.Scott.truncate_eq_of_high,
      ``VCSimpler.Scott.truncate_mem_highSegments_iff,
      ``VCSimpler.Scott.high_segments_count,
      ``VCSimpler.Scott.segment_fibre_count,
      ``VCSimpler.Scott.fibre_count,
      ``VCSimpler.Scott.AllProcesses.internalRank_mk,
      ``VCSimpler.Scott.segment_minimum_count]),
    ("Terminal ranks, carrier sizes and segments at all limits", [
      ``VCSimpler.Scott.ranks_of_determining,
      ``VCSimpler.Scott.ranks_of_generic,
      ``VCSimpler.Scott.processRank_card_le,
      ``VCSimpler.Scott.process_realized_on_iff,
      ``VCSimpler.Scott.process_realized_size_iff,
      ``VCSimpler.Scott.LimitSegments.truncate_surjective,
      ``VCSimpler.Scott.LimitSegments.truncate_bijective,
      ``VCSimpler.Scott.LimitSegments.mem_high_iff,
      ``VCSimpler.Scott.LimitSegments.mem_high_iff_rank,
      ``VCSimpler.Scott.LimitSegments.high_count,
      ``VCSimpler.Scott.LimitSegments.fibre_count,
      ``VCSimpler.Scott.LimitSegments.large_fibres_count,
      ``VCSimpler.Scott.LimitSegments.singleton_fibres_count,
      ``VCSimpler.Scott.LimitSegments.count,
      ``VCSimpler.Scott.LimitSegments.levels_eq_iff,
      ``VCSimpler.Scott.LimitSegments.levels_count,
      ``VCSimpler.Scott.LimitSegments.levels_fibre_count,
      ``VCSimpler.Scott.LimitSegments.realized_on_iff,
      ``VCSimpler.Scott.LimitSegments.realized_size_iff,
      ``VCSimpler.Scott.LimitSegments.le_internalRank_of_high,
      ``VCSimpler.Scott.LimitSegments.minimum_iff_exhausted,
      ``VCSimpler.Scott.LimitSegments.minimum_count]),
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
      ``VCSimpler.Reading.terminal_stable]),
    ("tuple degrees and ideals", [``VCSimpler.Reading.realized_iff_grade,
      ``VCSimpler.Reading.rkLe_iff, ``VCSimpler.Reading.tupleGrade_of_occurs,
      ``VCSimpler.Reading.tupleGrade_surjective, ``VCSimpler.Reading.realizes_ideal]),
    ("pointed chains", [``VCSimpler.Reading.flat_image, ``VCSimpler.Reading.generic_of_pointed_cover]),
    ("countable degree witnesses", [``VCSimpler.Reading.countable_samples,
      ``VCSimpler.Reading.countable_rkLe_iff, ``VCSimpler.Reading.countable_realizes_ideal,
      ``VCSimpler.Reading.countable_tupleGrade_surjective]),
    ("two moves over a base", [``VCSimpler.TupleMoves.transfer_base,
      ``VCSimpler.TupleMoves.two_moves_stable]),
    ("minimal sentence", [``VCSimpler.finite_profile_minimal]),
    ("optional protections", [``VCSimpler.BinaryJoin.LabelData.selected_left,
      ``VCSimpler.BinaryJoin.LabelData.selected_right,
      ``VCSimpler.BinaryJoin.Input.selected_exact_left,
      ``VCSimpler.BinaryJoin.Input.selected_exact_right]),
    ("color conservation", [``VCSimpler.BinaryJoin.LabelData.colorLaw]),
    ("palette permutations", [``VCSimpler.Palette.orbit, ``VCSimpler.Palette.rename,
      ``VCSimpler.Palette.fits, ``VCSimpler.Palette.count_types]),
    ("interval obstruction", [``VCSimpler.ColorFork.endpoints, ``VCSimpler.ColorFork.no_amalgam]),
    ("colored chart lists", [``VCSimpler.Colored.below_iff, ``VCSimpler.Colored.principal_failure]),
    ("ordinary colored spans and reception", [``VCSimpler.Chart.plain_strip,
      ``VCSimpler.Chart.colored_span, ``VCSimpler.Reading.names_iff_pattern]),
    ("sharp color bound", [``VCSimpler.ColorFork.sharp]),
    ("two-sided colored protection", [``VCSimpler.Chart.Painted.Joined.meet,
      ``VCSimpler.Chart.Painted.amalgamate]),
    ("earlier bases in actual receivers", [``VCSimpler.Reading.Context.earlierBase_iff,
      ``VCSimpler.Reading.Context.earlierBase_exists_iff,
      ``VCSimpler.Reading.Context.no_earlierBase_of_successor]),
    ("two copies of a row", [``VCSimpler.RowCost.low_on_trace]),
    ("missing lists", [``VCSimpler.ListDescent.infinitely_many,
      ``VCSimpler.ListDescent.two_steps]),
    ("imitation over a parameter", [``VCSimpler.Cuts.no_cofinal_test,
      ``VCSimpler.Cuts.cut_test]),
    ("two marks and half graphs", [``VCSimpler.Cuts.split_marks,
      ``VCSimpler.Cuts.no_rectangles, ``VCSimpler.Cuts.no_mixed_cover,
      ``VCSimpler.Cuts.half_graph]),
    ("a single finite diagram", [``VCSimpler.Cuts.one_diagram,
      ``VCSimpler.Cuts.raw_half_graph]),
    ("diagrams or profiles", [``VCSimpler.Cuts.profile_half_graph,
      ``VCSimpler.Cuts.diagram_or_profiles]),
    ("positive comparisons", [``VCSimpler.Cuts.before_preorder, ``VCSimpler.Cuts.positive_iff,
      ``VCSimpler.Cuts.one_reversal]),
    ("first-mark rejection", [``VCSimpler.Cuts.reject_sound, ``VCSimpler.Cuts.reject_mono,
      ``VCSimpler.Cuts.reject_or_approx, ``VCSimpler.Cuts.rejection_matrix,
      ``VCSimpler.Cuts.rejection_or_profiles]),
    ("hidden positions on pairs", [``VCSimpler.PairCut.restrict_request,
      ``VCSimpler.PairCut.list_inclusion_iff, ``VCSimpler.PairCut.genuine_singleton,
      ``VCSimpler.PairCut.no_comparison]),
    ("two consecutive marks", [``VCSimpler.Cuts.approximation_matrix,
      ``VCSimpler.Cuts.two_marks]),
    ("three-vertex reversal", [``VCSimpler.PairCut.Three.reversal]),
    ("maximal configuration rows", [``VCSimpler.Hidden.Side.commute,
      ``VCSimpler.Hidden.joint_mono, ``VCSimpler.Hidden.exact_image, ``VCSimpler.Hidden.greatest]),
    ("moving return maps", [``VCSimpler.Returns.word_criterion, ``VCSimpler.Returns.union_guard,
      ``VCSimpler.Returns.menus_iff, ``VCSimpler.Returns.drift]),
    ("one moving point", [``VCSimpler.Delay.first_failure, ``VCSimpler.Delay.delayed]),
    ("exact late split", [``VCSimpler.Reading.rigid_after, ``VCSimpler.Reading.exact_split]),
    ("packing finitely many marks", [``VCSimpler.Packing.pack_or_approximate,
      ``VCSimpler.Packing.certificate]),
    ("upper bounds on lists", [``VCSimpler.ListDescent.theory_le, ``VCSimpler.ListDescent.upper_or_approx,
      ``VCSimpler.ListDescent.sandwich]),
    ("pointed uniqueness from one side", [``VCSimpler.Delay.extend_at_limit,
      ``VCSimpler.Delay.pointed_unique]),
    ("terminal realization", [``VCSimpler.UncountableModel.countable_complete_at,
      ``VCSimpler.Generic.grow_seed, ``VCSimpler.Generic.seed_copy,
      ``VCSimpler.Reading.low_pair, ``VCSimpler.Reading.census_iff]),
    ("exact countable census", [``VCSimpler.Reading.Records.admissible,
      ``VCSimpler.Reading.Records.terminal, ``VCSimpler.Reading.Records.unique,
      ``VCSimpler.Reading.terminal_record, ``VCSimpler.Reading.potential_iff_record,
      ``VCSimpler.Reading.iso_iff_record, ``VCSimpler.Reading.code_iff,
      ``VCSimpler.Reading.code_bijective, ``VCSimpler.Reading.census_stage]),
    ("source deletion", [``VCSimpler.Reading.incoming, ``VCSimpler.Reading.rounds_iff,
      ``VCSimpler.Reading.prune_successor, ``VCSimpler.Reading.survives_top,
      ``VCSimpler.Reading.survives_round, ``VCSimpler.Reading.read_stamp]),
    ("stamps from arrows alone", [``VCSimpler.Reading.outgoing,
      ``VCSimpler.Reading.forward_iff, ``VCSimpler.Reading.pathSize_iff,
      ``VCSimpler.Reading.forest_stamp]),
    ("forest classification", [``VCSimpler.Reading.link_iff, ``VCSimpler.Reading.star_iff,
      ``VCSimpler.Reading.Records.view, ``VCSimpler.Reading.forest_classifies]),
    ("acyclicity", [``VCSimpler.Tables.leaf, ``VCSimpler.Reading.finite_leaf,
      ``VCSimpler.Reading.forest_acyclic]),
    ("rank cut", [``VCSimpler.Reading.survives_rank, ``VCSimpler.Reading.erased_rank,
      ``VCSimpler.Reading.finite_bound_rank, ``VCSimpler.Reading.unbounded_rank,
      ``VCSimpler.Reading.rankCut_iff]),
    ("first stationary round", [``VCSimpler.Reading.grade_one_stamp,
      ``VCSimpler.Reading.erased_before, ``VCSimpler.Reading.first_stationary,
      ``VCSimpler.Reading.height_from_stopping_time]),
    ("tests on actual models", [``VCSimpler.Reading.model_forest,
      ``VCSimpler.Reading.model_stopping_time, ``VCSimpler.Reading.model_rank_test,
      ``VCSimpler.Reading.unique_at_cut])]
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
