import VCSimpler.FO

/-! # A short counterexample to the first-order Vaught conjecture

Run `lake build` and then `lake env lean scripts/FirstOrderGuide.lean` at the
repository root. Each `#check` prints a declaration and its type. In an editor
with Lean support, use Go to Definition to read the proof.

The numbers below follow the definitions, lemmas, and propositions of the paper.
The guide checks the names against the library. For an audit of proof dependencies
run `lake env lean scripts/FirstOrderAudit.lean`.
-/

open VCSimpler.FO

-- Main theorem
-- Start with the graph theorem. The last two declarations count relational
-- presentations up to isomorphism and refute the conjecture as stated in TauCeti.
#check decidableFirstOrderCounterexample
#check Auxiliary.graph_spectrum
#check Auxiliary.graphTheory_modelCompleteCore
#check Auxiliary.graphTheory_presentation_count
#check not_firstOrderVaughtConjecture

-- 2.1–2.4. Blocks, reductions, departure times and admissibility
-- A block records closed sets, grades and rows. Laws gives their compatibility conditions.
-- Change is the paper’s reduction relation.
#check UnsignedCode.Data
#check UnsignedCode.Embedding
#check Unsigned.Change
#check Unsigned.Legal
#check UnsignedCode.Laws
#check UnsignedCode.Admissible
#check UnsignedCode.admissible_iff
#check Auxiliary.EffectiveBlock.primrec_admitted

-- S1–S5. The auxiliary theory
-- The language of S is relational. Unary predicates represent sorts and constants. Each
-- function is represented by its graph.
#check Auxiliary.orderTheory
#check Auxiliary.nodeTheory
#check Auxiliary.markTheory
#check Auxiliary.weightTheory
#check Auxiliary.rowTypingTheory
#check Auxiliary.tableTheory
#check Auxiliary.mapTheory
#check Auxiliary.mapWeightTheory
#check Auxiliary.mapBlockTheory
#check Auxiliary.legalExtensionTheory
#check Auxiliary.theory
#check Auxiliary.model_iff
#check Auxiliary.EffectiveMaps.primrec_legalInputs

-- 2.5 and T1–T3. Tests and the graph theory
-- T has adjacency as its only symbol. The tests define S on the centers. The partition theorem
-- gives the matching and Henson extension properties.
#check TestIndices.Atom.size
#check TrianglePattern.Single
#check TriangleGraph.T1
#check TriangleGraph.T2.literal
#check TriangleGraph.T2.axioms
#check TriangleGraph.Scheme.axioms
#check TriangleGraph.theory
#check Auxiliary.graphTheory
#check Auxiliary.graph_partition

-- 3.1. Presentations and lifting a graph move
-- A graph presents the input structure on its centers. For the effective
-- construction on ℕ, Correct specifies the input atomic diagram. The two
-- endpoints determine a finite list of atoms before any answers are read.
#check TriangleGraph.present_model
#check TriangleGraph.Frame.Effective.Correct
#check Auxiliary.GraphQueries.prim_atoms
#check Auxiliary.GraphQueries.prim_edge
#check Auxiliary.GraphQueries.edge_iff
#check Auxiliary.graphOfDiagram_uniform
#check Auxiliary.computable_graph_presentation
#check TriangleGraph.Presents.lift_structure
#check TriangleGraph.Presents.descend_structure
#check Auxiliary.graph_iso_iff
#check TriangleGraph.FiniteMove.graph_move
#check Auxiliary.graph_hom_embedding
#check Auxiliary.graph_diameter_three
#check TriangleGraph.henson_over_iso

-- Further consequences of 3.1. The canonical graph map is a closed embedding.
-- Reading the centers in increasing order recovers the original S-model exactly.
-- Starting with a T-model gives an isomorphic graph after the two operations.
#check Auxiliary.isClosedEmbedding_graphReduction
#check Auxiliary.graphReduction_iso_iff
#check Auxiliary.continuous_graphRecovery
#check Auxiliary.graphRecovery_iso_iff
#check Auxiliary.graphRecovery_graphReduction
#check Auxiliary.graphReduction_graphRecovery_iso

-- The same maps work uniformly for computable families on ℕ.
#check Auxiliary.computable_enumerateCenters
#check Auxiliary.computable_graphReduction_iff
#check Auxiliary.computable_graphRecovery
#check Auxiliary.computable_copy_iff

-- 3.2. Deleting partner edges
-- The model companion is the theory of the Henson triangle-free graph.
#check TriangleGraph.Erasure.triangle_free
#check TriangleGraph.Erasure.restore_erase
#check TriangleGraph.Erasure.unique_expansion
#check Auxiliary.erasedGraph_modelCompanion Auxiliary.auxiliary_satisfiable

-- 3.3. Finite levels, completeness and decision procedures
-- Both consequence sets are decidable. For S, EffectiveDiagram.presentation
-- compiles S1–S5 into an equivalent list of universal-existential sentences.
-- Membership in the exact range of its enumerator is primitive recursive.
-- For T there are two results. The specific T1–T3 compilation has primitive
-- recursive membership. Separately, all universal-existential consequences
-- form a decidable universal-existential axiomatization.
#check Auxiliary.realizesOrder
#check Auxiliary.FiniteIso.isomorphic
#check Auxiliary.FiniteIso.extend_embedding
#check Auxiliary.theory_isComplete
#check Auxiliary.graphTheory_isComplete
#check Auxiliary.auxiliary_modelComplete
#check Auxiliary.graph_modelComplete
#check Auxiliary.theory_decidable
#check Auxiliary.graphTheory_decidable
#check Auxiliary.EffectiveDiagram.presentation
#check Auxiliary.EffectiveDiagram.model_presentation_iff_univ
#check Auxiliary.EffectiveDiagram.presentation_forall_exists
#check Auxiliary.EffectiveDiagram.primrec_presentationCode
#check Auxiliary.EffectiveDiagram.range_presentationCode
#check Auxiliary.EffectiveDiagram.primrec_range_presentationCode
#check Auxiliary.EffectiveDiagram.primrec_presentation
#check Auxiliary.theory_decidable_axiomatization
#check TriangleGraph.EffectiveRequests.primrec_t3Theory
#check TriangleGraph.EffectiveRequests.primrec_graphPresentation_presentation
#check TriangleGraph.EffectiveRequests.model_graphPresentation_presentation_iff
#check Auxiliary.graphTheory_decidable_fragment

-- Further consequences of 3.3. In each language, one algorithm decides truth
-- with parameters throughout any computable family. The two diagramCodes
-- results also reject malformed inputs and formulas of the wrong arity.
#check Auxiliary.PrimeEffective.elementaryDiagram_family
#check Auxiliary.PrimeEffective.computable_diagramCodes
#check Auxiliary.PrimeEffective.elementaryDiagram
#check Auxiliary.EffectiveDecision.prim_translateCode
#check Auxiliary.EffectiveDecision.translateCode_correct
#check Auxiliary.elementaryDiagram_family
#check Auxiliary.computable_diagramCodes
#check Auxiliary.elementaryDiagram

-- For each fixed formula and tuple, the truth set is clopen in the
-- space of models with the topology of the atomic diagram.
#check Auxiliary.isClopen_graph_realize
#check Auxiliary.isClopen_auxiliary_realize

-- 3.4. Effective positive elimination
-- The elimination procedure is uniform in the number of free variables.
#check Auxiliary.graphTheory_positive_elimination

-- 3.5. Exceptional models and smallness
-- The code records the order tail, the near levels and the number of elements outside the
-- named sorts.
#check Auxiliary.Exceptional.isomorphic
#check Auxiliary.Exceptional.missing
#check Auxiliary.theory_small
#check Auxiliary.graphTheory_small

-- 3.6. The computable prime model and the finite graph age
-- The prime graph has a computable elementary diagram. The proof uses isolating diagrams. The
-- weak limit and failure of cofinal amalgamation refer to induced embeddings of finite graphs.
#check Auxiliary.graphTheory_computable_prime
#check Auxiliary.theory_computable_prime
#check Auxiliary.PrimeModel.GraphCandidate.weak_limit
#check Auxiliary.FiniteGraphAge.inAge_iff_described
#check Auxiliary.graphTheory_decidable_age
#check Auxiliary.AgeProof.wap
#check Auxiliary.AgeProof.no_cap

-- 3.7. Marked paths, survivor classes and systems
-- A survivor is an equivalence class of runs that agree eventually.
#check Auxiliary.existsUnique_markedPath
#check Auxiliary.Survival.Point
#check Unsigned.System

-- 3.8. The isolated type and the Rado extension property
-- The Rado graph is characterized by its finite extension property. The last two declarations
-- give that property in S and in T.
#check Auxiliary.Rado.isolated
#check Auxiliary.Rado.isolated_T
#check Auxiliary.Rado.extension_S
#check Auxiliary.Rado.extension_T

-- 3.9. Survival, preimages and realization
-- S5 gives a node at every level even when the marks are omitted. With
-- cofinal constants we can choose the marks to realize any countable system.
#check Auxiliary.Survival.system
#check Auxiliary.Survival.system_reads
#check Auxiliary.Preimages.onto
#check Auxiliary.Preimages.infinite_ranges
#check Auxiliary.Construction.unmarkedTheory
#check Auxiliary.Construction.reductLaws_of_unmarked
#check Auxiliary.Construction.ReductLaws
#check Auxiliary.Construction.ReductLaws.realize_system
#check Auxiliary.realize_system_with_unused_count

-- 3.10. Matching and the orbits of level-one edges
-- The exact lifting statement prescribes the entire enlarged block. The last four declarations
-- treat the unnumbered orbit calculation following the lemma.
#check Auxiliary.CutLift.Concrete.Cut.exact_forth
#check Auxiliary.CutLift.Concrete.lift_over
#check Auxiliary.CutLift.Concrete.lift_prescribed
#check Auxiliary.LevelOneOrbit.path_model
#check Auxiliary.LevelOneOrbit.graph_path_model
#check Auxiliary.Survival.path_model_lifetimes
#check Auxiliary.Survival.infinite_graphEdgeOrbits

-- 3.11. Restriction and lifting
-- Departures are represented by nested sets of points. The row inequality is stated for a
-- block in a round.
#check Unsigned.Change.trans
#check Unsigned.Change.restrict
#check Unsigned.Legal.restrict
#check Unsigned.Legal.lift
#check Unsigned.Legal.lift_of_grade_eq
#check Unsigned.Round.row_le

-- 3.12. Admissible amalgamation
-- The two cases give the grade-preserving extension and the prescribed row.
-- The generic construction leaves the final grade free.
#check Unsigned.ExactAmalgam.extend
#check Unsigned.ExactAmalgam.case_a
#check Unsigned.ExactAmalgam.case_b
#check Unsigned.ExactAmalgam.free

-- 3.13. One departure and the canonical deletion process
-- The supremum of the rows gives the canonical times. Uniqueness applies at unbounded grade
-- when an assignment is finite somewhere.
#check Unsigned.System.b
#check Unsigned.System.lawful_b
#check Unsigned.System.unique
#check Unsigned.System.remaining
#check Unsigned.System.exists_height

-- 3.14. Copying at a stage
-- The equivalence in copy_iff_cap is for unbounded grade. The equal-grade case is also
-- included in copy_at_cut.
#check Unsigned.System.LinearLabels.Copy.copy_at_cut
#check Unsigned.System.LinearLabels.Copy.copy_iff_cap
#check Unsigned.System.LinearLabels.Copy.necessary

-- 3.15. Counting and matching
-- The structure lists the exceptions, the countability of each height and the required
-- back-and-forth comparison. The theorem constructs all three.
#check Auxiliary.CountingAndMatching
#check Auxiliary.countingAndMatching

-- 3.16. Generic systems and the well-founded part
-- The comparison uses the order type of the well-founded initial segment.
-- Embeddings preserve marked paths, so the generic graphs cannot embed
-- into the distinguished prime graph.
#check Unsigned.LabelLift.generic
#check Unsigned.System.LinearLabels.Generic.initial_segment_iff
#check Unsigned.System.LinearLabels.Generic.iso_iff_w_eq
#check Auxiliary.GenericGraphs.height
#check Auxiliary.GenericGraphs.iso_iff
#check Auxiliary.GenericGraphs.genericSystems
#check Auxiliary.PrimeModel.GraphCandidate.noHeight
#check Auxiliary.GraphHeight.no_embedding_into_prime
#check Auxiliary.GenericGraphs.not_prime

-- 3.17. Thinness by stabilization of finite maps
-- The stabilization argument produces two isomorphic graphs across the
-- two compact subsets of a putative perfect family.
#check TriangleGraph.NatModel.Stabilization.stable
#check TriangleGraph.NatModel.Stabilization.compact_overlap
#check Auxiliary.graphTheory_perfect_pair_stabilization
