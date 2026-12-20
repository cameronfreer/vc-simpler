import VCSimpler

/-!
Run `lake env lean scripts/ScottGuide.lean` after `lake build`.
The tables in ScottProcesses.md count realized processes. In each pair
`Scott` refers to the infinitary sentence and `Wide` to the first-order graph theory.
-/

open VCSimpler VCSimpler.FO.TriangleGraph

-- Levels, stabilization and equality of full processes
#check Scott.processRank_def
#check Scott.rank_le_iff_projection_injective
#check Wide.processRank_le_iff_projection_injective
#check Scott.processThrough_eq_iff
#check Wide.graphProcess_eq_iff

-- Counts for the two ranks separately, then for a prescribed pair
#check Scott.process_rank_spectrum
#check Scott.internal_rank_spectrum
#check Wide.rank_counts
#check Wide.rank_counts_on
#check Scott.joint_rank_spectrum
#check Wide.jointMultiplicity
#check Wide.joint_counts
#check Wide.joint_counts_on

-- Existence of a countable representative and number of such processes
#check Scott.countable_representative_iff
#check Wide.processRank_lt_iff
#check Scott.countable_rank_processes_card
#check Wide.countable_rank_processes_card

-- Minimum size of a full process or a segment of nonzero limit length
#check Scott.process_realized_size_iff
#check Wide.graphProcess_mem_size_iff
#check Wide.minimum_induced
#check Scott.LimitSegments.realized_size_iff
#check Wide.graphSegmentAt_mem_on_iff

-- Comparison and counts at any nonzero limit
#check Scott.initial_iff
#check Wide.graphSegmentAt_eq_iff_of_limit
#check Scott.LimitSegments.levels_count
#check Wide.graphSegmentsAt_card
#check Wide.segmentsAtOn_card
#check Scott.LimitSegments.large_fibres_count
#check Wide.highSegmentsAtEquiv
#check Wide.highSegmentsAt_count
#check Wide.highSegmentsAt_empty
#check Scott.LimitSegments.levels_fibre_count
#check Wide.extensionsAt_count_of_limit
#check Wide.extensionsAtOn_count_of_limit
#check Scott.LimitSegments.minimum_count
#check Wide.extensionsAt_internal_limit

-- Segments through all countable depths
#check Scott.segments_count
#check Wide.graphSegments_count
#check Wide.segmentsOn_count
#check Scott.truncate_eq_iff
#check Wide.segment_eq_iff
#check Scott.high_segments_count
#check Wide.highSegments_count
#check Wide.highSegmentsOn_count

-- How many full processes extend a given segment?
#check Scott.segment_fibre_count
#check Wide.extensions_count_of_low
#check Wide.extensions_count_of_high
#check Wide.extensionsOn_count_of_low
#check Wide.extensionsOn_count_of_high

-- For each segment arising at uncountable rank, the unique extension
-- of least internal rank and its possible carrier sizes
#check Scott.segment_minimum_count
#check Wide.extensions_internal_omega_one
#check Wide.mem_segmentsOn_iff_of_high
#check Wide.extensionsOn_empty_of_countable

-- Total numbers of full processes
#check Scott.all_processes_count
#check Wide.realizedProcesses_univ_card_eq
#check Wide.realizedProcessesOn_card_eq

-- Isomorphism classes within a single process
#check Scott.maximal_every_class
#check Scott.maximal_rigid_every_class
#check FO.Auxiliary.maximal_rigid_of_represented
#check FO.Auxiliary.rigid_scott_spectrum
#check Wide.graphTypes_card
#check Wide.rigidTypes_card
#check Wide.maximal_rigid_of_internal_le_omega_one

-- Classification in terms of each construction
#check Reading.census_iff
#check Reading.code_bijective
#check Reading.forest_classifies
#check Wide.process_eq_iff_terminal
#check Scott.ranks_of_generic
#check Scott.ranks_of_determining
#check Wide.exceptional_rank_lt
#check Wide.ranks_of_system
