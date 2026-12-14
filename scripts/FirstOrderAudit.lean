import VCSimpler
import Lean

/-! Run with `lake env lean scripts/FirstOrderAudit.lean`.
This checks the listed lemmas of the direct construction. The first-order
theory and its model classification are not declarations in this audit. -/

open Lean VCSimpler VCSimpler.FO

-- Importing the first-order modules leaves the old language in binary mode.
example : PartPolicy true := inferInstance
example (p : Tables (Fin 4)) {U} (closed : p.closed U) (large : 1 < U.card) :
    Splits p.closed U := p.binary closed large

-- Neither chart in this span is a one-point extension. This checks that
-- the arbitrary-parts specialization really is available outside the file.
attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩
example (f : Fin 1 ↪ Fin 4) :
    Nonempty (Chart.Placement f (Fin.castAddEmb 2) (Fin 6)) :=
  ⟨FO.placement f 2 True⟩

run_cmd do
  let targets := [``Tokens.canonical, ``Tokens.unique, ``supported_iff, ``VCSimpler.FO.clone, ``VCSimpler.FO.stabilize,
    ``Similarity.cross_iff, ``Similarity.triangle, ``Similarity.parent,
    ``Requests.complete, ``Admission.finish, ``FO.automatic, ``through_all_cuts, ``FO.product, ``attach, ``forget_exact,
    ``serve, ``FO.fit, ``Intrinsic.Offer.lift, ``Intrinsic.extend, ``Intrinsic.Lists.finish,
    ``Intrinsic.bounded_finite, ``Intrinsic.hereditary, ``Intrinsic.admission_iff, ``Intrinsic.finish,
    ``Intrinsic.amalgamate, ``Intrinsic.fit_admitted, ``Intrinsic.admitted_empty,
    ``Intrinsic.admitted_singleton, ``Intrinsic.System.receives, ``one_move, ``Covers.legal_b, ``Covers.resolved, ``Covers.determines,
    ``recover, ``stabilize_matches, ``compact_match, ``Intrinsic.System.receiver_zero,
    ``Intrinsic.System.Receiver.project, ``Intrinsic.System.Receiver.oneMove,
    ``Intrinsic.System.receiver_limit, ``Intrinsic.System.Receiver.unique,
    ``Intrinsic.System.last_stage, ``Intrinsic.Generic.Chain.all_extensions,
    ``Intrinsic.Generic.exists_receiver, ``Intrinsic.Generic.cofinal_heights, ``countable_slice,
    ``Supports.Block.realize, ``Supports.Block.unique, ``Supports.Block.restrict,
    ``Supports.Block.trace_part, ``Supports.Block.level_least, ``Supports.Block.card_support,
    ``Supports.Block.support_injective, ``Intrinsic.System.Receiver.advance,
    ``Intrinsic.System.View.lawful_limit, ``Intrinsic.System.Receiver.terminal_exact,
    ``Intrinsic.System.Receiver.terminal_alternative, ``Intrinsic.System.iso_of_determining,
    ``Intrinsic.System.iso_of_bounded, ``Intrinsic.System.Receiver.classify,
    ``Intrinsic.System.countable_height, ``Intrinsic.System.count_types,
    ``Intrinsic.System.compact_overlap, ``Intrinsic.System.compact_countable,
    ``Signature.countable_language, ``Signature.finite_truncation,
    ``Tables.WeakLegal.restrict_lawful, ``Tables.WeakLegal.minimalOver_iff_factor,
    ``Tables.WeakLegal.lift_schedule, ``Tables.WeakLegal.lift_on_minimal,
    ``TableCode.row_iff, ``TableCode.thin_iff, ``TableCode.diagonal,
    ``OneSide.trace_C, ``OneSide.trace_D, ``OneSide.minimal_C, ``OneSide.protected_top,
    ``Intrinsic.Witness.weak, ``Intrinsic.Witness.admitted,
    ``Intrinsic.System.Receiver.simultaneous, ``Intrinsic.System.Receiver.projected_gradeBound,
    ``Cycle.rigid, ``Cycle.no_cross,
    ``Factorial.canonical, ``Factorial.unique, ``Signed.Signs.trans, ``Signed.Signs.trace,
    ``Signed.Signs.forget, ``Signed.Block.Legal.based_iff, ``Signed.Block.Legal.weak,
    ``Signed.Block.Legal.lift_based, ``Signed.Block.Legal.factor, ``Signed.Join.change_iff,
    ``Signed.Join.lift_left, ``Signed.Join.lift_right, ``Signed.Join.lift_part,
    ``Signed.Join.keep_left, ``Signed.Join.keep_right, ``SignedCode.countable_language,
    ``SignedCode.finite_truncation, ``SignedCode.edge_iff, ``SignedCode.change_iff,
    ``SignedCode.determined_of_tupleR, ``SignedCode.Displays.unique, ``Signed.Cut.legal_b,
    ``Signed.Cut.least, ``Signed.Cut.unique,
    ``SignedCode.Displays.positive, ``SignedCode.Displays.negative, ``SignedCode.Displays.edge,
    ``Signed.MarkerBlock.legal, ``Signed.MarkerBlock.admission_size,
    ``Signed.MarkerBlock.positive_low, ``Signed.MarkerBlock.schedule_lawful,
    ``Signed.MarkerBlock.schedule_exhausts, ``Signed.MarkerBlock.forces_cap,
    ``Signed.MarkerBlock.survivor_magnitude, ``EdgeChain.overlap, ``EdgeChain.light_iff,
    ``EdgeChain.least_triple, ``EdgeChain.no_finite_closure, ``EdgeChain.legal,
    ``Colour.rigid, ``Colour.noncontainment, ``Colour.Copy.range_rigid, ``Colour.no_cross,
    ``Colour.copy_add_pattern_iff, ``ColourModels.fresh_witness, ``ColourModels.test_iff,
    ``ColourModels.literal_iff, ``ColourModels.lift_iso, ``ColourModels.owner_sequence,
    ``ColourModels.exists_marked, ``ColourModels.exists_generic,
    ``Subdivision.Links.isBipartite, ``Subdivision.Links.three_lengths_le_cycle,
    ``Subdivision.Links.cycle_length_ge, ``Subdivision.Links.short_path,
    ``Subdivision.Links.coding_graph, ``Subdivision.Links.hub_iff_core,
    ``Subdivision.Links.linkTest_iff_label, ``Subdivision.Links.xTest_iff,
    ``Subdivision.Links.yTest_iff, ``Subdivision.Links.XTest.map, ``Subdivision.Links.YTest.map,
    ``HubFormulas.hub_existential, ``HubFormulas.realize_hub, ``HubFormulas.link_existential,
    ``HubFormulas.realize_link,
    ``OrderMarkers.mem_wfPart_iff, ``OrderMarkers.wfPartIso, ``OrderMarkers.tail_nonempty,
    ``OrderMarkers.late_record, ``OrderMarkers.Stage.remainder_eq_start,
    ``OrderMarkers.Stage.row_eq_grade, ``OrderMarkers.entry_iSup_eq_top,
    ``OrderMarkers.grade_iSup_eq_top, ``OrderMarkers.no_departure,
    ``OrderMarkers.Exhaustion.unbounded, ``OrderMarkers.Exhaustion.read,
    ``OrderMarkers.Exhaustion.step, ``OrderMarkers.Exhaustion.deletion,
    ``OrderCoding.isCompact_orders, ``OrderCoding.Slots.continuous_slot,
    ``OrderCoding.Slots.continuous_rank, ``OrderCoding.Links.continuous_graph,
    ``MarkerInjection.recover_hubs, ``MarkerInjection.readLength_graph,
    ``MarkerInjection.decode_graph, ``MarkerInjection.embeds_of_markers,
    ``ColourModels.exists_continuous, ``ColourLinks.allowed_length, ``ColourLinks.Family.rich,
    ``ColourLinks.Family.marked, ``ColourLinks.exists_embedding,
    ``Tokens.power, ``Supports.Rule.canonical, ``Supports.Rule.unique,
    ``Diamond.Named.map, ``Diamond.Diagram.shape_iff, ``Diamond.Diagram.named_iff,
    ``Diamond.Diagram.arrows, ``Diamond.Diagram.base_iff, ``Diamond.Diagram.decode,
    ``Diamond.Diagram.liftIso, ``Diamond.Match.embedding, ``Diamond.lift_iso,
    ``Diamond.pattern_allowed, ``Diamond.test_iff, ``Diamond.literal_iff, ``Diamond.rich,
    ``Diamond.Generic.attach, ``Diamond.exists_generic, ``Diamond.map_tests, ``Diamond.iso_iff,
    ``Signed.Block.part_retain, ``Signed.Block.retain_change, ``Signed.Block.retain_trace,
    ``Signed.Block.retain_lawful, ``Signed.Block.retain_legal,
    ``Diamond.test_existential, ``Diamond.realize_test, ``Diamond.realize_literal,
    ``TriangleGraph.tip_iff, ``TriangleGraph.tip_owner,
    ``TriangleGraph.fibre_matching, ``TriangleGraph.same_owner_blank,
    ``TriangleGraph.tips_triangle_free, ``TriangleGraph.cross_matching,
    ``TriangleGraph.henson_extension, ``TriangleGraph.henson_iff_infinite,
    ``TriangleGraph.exists_path_le_three, ``TriangleGraph.diameter_three,
    ``TrianglePattern.rigid, ``TrianglePattern.noncontainment,
    ``TrianglePattern.surjective, ``TriangleGraph.double_position,
    ``TriangleGraph.no_new_test, ``TriangleGraph.close_tips,
    ``TriangleGraph.T3.sparse, ``TriangleGraph.test_existential,
    ``TriangleGraph.realize_test,
    ``UnsignedCode.countable_language, ``UnsignedCode.finite_truncation,
    ``UnsignedCode.diagonal, ``UnsignedCode.determined,
    ``UnsignedCode.edge_iff, ``UnsignedCode.distinct_vertices,
    ``UnsignedCode.determined_of_tupleR, ``UnsignedCode.Displays.unique,
    ``Unsigned.Change.trans, ``Unsigned.Change.restrict,
    ``Unsigned.Change.rigid, ``Unsigned.Change.restore,
    ``Unsigned.Lifts.proper, ``Unsigned.Lifts.forget,
    ``Unsigned.Legal.cap_of_low, ``Unsigned.Legal.restrict,
    ``Unsigned.Legal.truncate, ``Unsigned.Legal.lift,
    ``Unsigned.Legal.lift_of_grade_eq, ``Unsigned.ScheduleLift.survivors,
    ``Unsigned.joint_card, ``Unsigned.Square.tie,
    ``Unsigned.Square.change_iff, ``Unsigned.Square.lift_left,
    ``Unsigned.Round.legal_b, ``Unsigned.Round.unique,
    ``Unsigned.Round.bit,
    ``TriangleGraph.Frame.Basic.owner,
    ``TriangleGraph.Frame.Basic.laws,
    ``TriangleGraph.Frame.Basic.tri,
    ``TriangleGraph.Frame.Basic.placed,
    ``TriangleGraph.Frame.valid_of_approx,
    ``TriangleGraph.Frame.basic_blank,
    ``TriangleGraph.Frame.basic_put,
    ``TriangleGraph.Frame.sound_attach,
    ``TriangleGraph.Frame.schedule,
    ``TriangleGraph.Frame.build,
    ``TriangleGraph.Frame.realize,
    ``TriangleGraph.T3.complete,
    ``TriangleGraph.lift_iso,
    ``TriangleGraph.Owner.map,
    ``TriangleGraph.Pattern.map,
    ``TriangleGraph.map_test,
    ``TriangleGraph.realize_literal,
    ``TriangleGraph.iso_iff,
    ``UnsignedCode.ForRule.countable_language,
    ``UnsignedCode.ForRule.edge_iff,
    ``UnsignedCode.ForRule.Displays.unique,
    ``Supports.Block.bound_of_trace_bound,
    ``Supports.Block.part_iff_trace,
    ``Supports.Block.part_iff_card_union,
    ``Supports.Block.of_factorial,
    ``Supports.Block.factorial_iff]
  for name in targets do
    let axioms ← collectAxioms name
    unless axioms.all [``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "nonstandard axioms in {name}: {axioms.toList}"
    logInfo m!"{name}: {axioms.toList}"
  logInfo m!"Checked {targets.length} first-order declarations"
