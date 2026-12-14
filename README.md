# A short disproof of Vaught's Conjecture

by Nathanael Ackerman, Cameron Freer, and Robin Knight

The Lean formalization develops
the one-point sentence `Coding.sentence`, its hierarchy, and the spectrum.
Import [`VCSimpler.Spectrum`](VCSimpler/Spectrum.lean) for the main results.
Start with
[`VCSimpler.PaperII`](VCSimpler/PaperII.lean) for the graph theorems, or see the [Paper II proof guide](#paper-ii-in-lean).
The full [`VCSimpler`](VCSimpler.lean) import adds the
[bounded-list tests](#which-extensions-occur), the [weighted pair test](#the-hierarchy-from-weighted-pairs) and
[Scott class counts](#scott-classes).

* `VCSimpler.finite_profile_spectrum` exhibits a countable relational language
  and an infinitary sentence with exactly ℵ₁ countable isomorphism types and
  no nonempty perfect family of pairwise nonisomorphic countable models.
* `VCSimpler.finite_profile_minimal` proves minimal uncountability in
  TauCeti's sense. At each countable depth, one back-and-forth class
  contains all but countably many isomorphism types.
* `VCSimpler.not_vaughtConjecture` applies this witness to TauCeti's
  perfect-set formulation of the infinitary Vaught conjecture.

## Proof guide

1. [Coding](VCSimpler/Coding.lean) asks for minimal **one-point** extensions.
   [Factor](VCSimpler/Factor.lean) factors a closed inclusion through charts
   that add one point each. [OnePoint](VCSimpler/OnePoint.lean) then recovers
   the finite extension property used by the hierarchy.
2. [Square](VCSimpler/Square.lean) joins two one-point extensions.
   [Strip](VCSimpler/Strip.lean) repeats this step along a chain, keeping
   track of which sides must be minimal. [RequestChain](VCSimpler/RequestChain.lean)
   adds a point at each step of the countable construction.
3. [ProjectReceiver](VCSimpler/ProjectReceiver.lean) proves
   `Reading.occurs_iff_cap`. One stage below a receiving successor, a finite
   donor occurs over its root exactly when one of its two permitted rows agrees
   with the next root offsets capped at the donor's top grade. This works for
   nonminimal donors too. Matching the root upstairs therefore transfers the
   entire list of extensions downstairs. [Interlevel](VCSimpler/Interlevel.lean)
   uses this to match any finite tuple at the cost of one stage.
4. [SuccessorTest](VCSimpler/SuccessorTest.lean) proves uniqueness directly.
   Any departure forces the whole row on a cover containing it whose
   grade is greater than its offset. Even a merely lawful resolved lift
   at unbounded grade receives, by `resolved_receives`. Taking arbitrarily high covers identifies
   each new offset with the supremum of its local row entries.
   [LastStage](VCSimpler/LastStage.lean) gives each countable model a last stage.
5. [TerminalAlternative](VCSimpler/TerminalAlternative.lean) finds a single
   cover that lets us receive a requested point whenever the terminal model
   has no determining root. At finite bound use a nonminimal extension at
   maximum grade. At unbounded grade every limiting offset is infinite,
   since any finite one would yield a
   [receiving successor](VCSimpler/CanonicalReceiver.lean).
6. [TerminalCount](VCSimpler/TerminalCount.lean) bounds the number of types at
   each height. [KnightDepth](VCSimpler/KnightDepth.lean) gives one back-and-forth
   type at depth α for models reaching α. TauCeti's characterization of
   minimal uncountability by concentration gives thinness. Only the
   forward direction of the match theorem is needed here. [Exactness](VCSimpler/Exactness.lean) proves the converse
   for named closed tuples in the full library.

### Which extensions occur?

[Age](VCSimpler/Age.lean) proves `Receiver.age` at any stage. A finite chart
occurs somewhere exactly when its top grade is within the bound.
[Occurrence](VCSimpler/Occurrence.lean) proves `Receiver.occurs_one_iff` for
a **specified root** and one new point. The tests are the grade bound,
agreement of one permitted donor row with the capped limiting offsets
on the root, and minimality of the donor if the root determines.
The finite witness is one common cover of a grade witness, a cap witness
and a witness to failure of determination. A minimal donor is received directly.

[SingleTest](VCSimpler/SingleTest.lean) proves `Receiver.occurs_iff`
for **arbitrary finite donors**. The stronger `Chart.one_point_test`
makes a nonminimal request equivalent to one fixed one-point request over
every copy of the root. One fresh point carries the requested grade and
root row. A second strip contains the original donor and is minimal over
the test. No rectangular protection theorem is used.

Fix a finite root A and a cutoff m. The new results concern all closed
subroots of A at once.

* `Receiver.finite_window` chooses a cover before choosing the subroot
  or the donor. On every larger cover the finite test gives the right
  answer for all donors of top grade at most m.
* `Receiver.fresh_finite` realizes any request that occurs with all its
  new points outside a prescribed finite set.
* [BoundedLists](VCSimpler/BoundedLists.lean) constructs a uniform
  one-point question. Above the root grade it reads numerical
  inequalities. At the grade of a positive flat root it tests failure
  of determination. `Receiver.bounded_list` proves that the extra test
  can be dropped outside the case in Proposition 5.4.
* [Sharpness](VCSimpler/Sharpness.lean) builds a receiver starting at
  any positive flat chart, keeping that chart determining.
  `Generic.flat_bit_sharp` realizes both answers with identical grade
  bound and root offsets, even before capping. `Generic.exact_height`
  realizes each countable height on ℕ.

### Reading the paper alongside Lean

Lean uses a forced nullary predicate for the empty chart, a separate
infinity conjunct and complete diagrams in its covers. The paper omits
the nullary predicate, requires strictly larger covers and separates
diagram implications. A common cover recovers the same finite chart
data in either presentation. The effective Π₂ syntax check is a paper
argument. For arbitrary finite donors, Lean proves the list test and
avoidance via one-point reduction. The paper iterates strips to obtain
the stronger simultaneous conclusion that the union with the given
cover is itself closed and minimal. The last compactness argument in
the paper is direct, while Lean uses TauCeti.

## The hierarchy from weighted pairs

On the remaining points, give each closed pair a weight at each endpoint
using that endpoint's entry in the pair's least row. The two weights can
differ. A point has a **peak** at d if an incident weight reaches d and
none reaches d + 1. `probe_iff_limiting` says that at an old top x some incident weight
reaches n exactly when the limiting offset at x reaches n. This works
even at a terminal stage, by tying a duplicate point to x when needed.

* Advance exactly when the finite peaks are unbounded
  (`Reading.reaches_succ_iff_peaks`).
* On that step, stamp each point of peak d with the current block and
  offset d (`Reading.peak_iff_stamp`). Keep the other remaining points.
* At limits intersect the remaining sets.

[Probe](VCSimpler/Probe.lean) and [PairStep](VCSimpler/PairStep.lean)
use the weights already present in the language. The standalone spectrum
proof needs neither the pair tests nor the manuscript's unweighted path
calculation.

## Paper II in Lean

The terminal record, directed graph and rank test refer to the same sentence
as in Paper I. All names below belong to `VCSimpler.Reading`.

| Paper II | Lean statement | Meaning |
| --- | --- | --- |
| §5, terminal census | [`census_iff`](VCSimpler/Census.lean), [`censusEquiv`](VCSimpler/ModelCode.lean) | Every legal height and tag occurs exactly once on the isomorphism quotient. |
| §6, one block | [`rounds_iff`](VCSimpler/Arrows.lean), [`survives_top`](VCSimpler/Pruning.lean) | At grade d, surviving i rounds means the least offset reaches d + i. After ω times the stage ordinal the survivors are precisely the current top. |
| §6, reading the labels | [`forest_stamp`](VCSimpler/PathSize.lean) | Outgoing paths give the singleton grade. Incoming paths give the ordinal round. |
| §6, terminal distinctions | [`star_iff`](VCSimpler/Links.lean), [`Records.view`](VCSimpler/RecordView.lean) | A bound, whether the least row is constant, and the presence of a point with no remaining link determine the tag. |
| Theorem 1.2, isomorphism | [`forest_classifies`](VCSimpler/ForestIso.lean), [`forest_acyclic`](VCSimpler/Acyclic.lean) | The single binary relation `Edge` classifies countable models. Its underlying simple graph is acyclic. |
| §6, first stationary round | [`first_stationary`](VCSimpler/StoppingTime.lean) | The quotient by ω recovers the height, including at empty top and unbounded grade. |
| Proposition 6.3 | [`rankCut_iff`](VCSimpler/ForestRank.lean), [`model_rank_test`](VCSimpler/PaperII.lean) | Bounding the well-founded predecessor ranks, including an extra common root, gives exactly the height and record criterion at every cut. |

`Tag` uses `.inr K` for a generic bound, including zero and infinity.
`.inl (j,true)` means a determining root of positive grade j with a uniform
row. `.inl (j,false)` means a bounded last block and requires j ≥ 2.
The bound-zero generic first occurs at positive height.

The extra root in `RankCut` distinguishes two cases at a positive limit.
If the last top is empty, the individual ranks are all below the cut
and the common root attains it. In the unbounded generic there is an
infinite path below that root. The new theorem applies to arbitrary cuts
and isolates the model-theoretic part of the effective upper bound.

## Scott classes

For a tuple a, write r(a) for its orbit rank in TauCeti. The **process rank**
is R = supₐ r(a), and the **internal Scott rank** is S = supₐ (r(a) + 1).
[ScottClasses](VCSimpler/ScottClasses.lean) counts models of `Coding.sentence`
up to potential isomorphism on arbitrary carriers in each universe.
[RankInvariance](VCSimpler/RankInvariance.lean) proves both ranks invariant.

| Condition | Number of classes | Theorem in `VCSimpler.Scott` |
| --- | ---: | --- |
| R = ω₁ | ℵ₀ | [`process_count`](VCSimpler/ProcessCount.lean) |
| S = ω₁ | 1 | [`internal_count`](VCSimpler/InternalCount.lean) |
| S = ω₁ + 1 | ℵ₀ | [`successor_count`](VCSimpler/InternalCount.lean) |
| Equal realized levels below ω₁ | ℵ₁ | [`segments_count`](VCSimpler/Segments.lean) |
| R = δ, any ordinal | ≤ ℵ₀ | [`countable_at_rank`](VCSimpler/TotalCount.lean) |
| R = δ, a positive limit below ω₂ | ℵ₀ | [`cut_count`](VCSimpler/TotalCount.lean) |
| All full processes | ℵ₂ | [`all_processes_count`](VCSimpler/TotalCount.lean) |

The proof gives an explicit equivalence
[`Scott.processEquiv`](VCSimpler/ProcessCount.lean) from the classes
of process rank ω₁ to `ℕ∞`. Its value on any representative is its
grade bound at ω₁. Code zero singles out the unique class of internal
rank ω₁. Every other code, including infinity, gives internal rank ω₁ + 1.

1. [Age](VCSimpler/Age.lean) proves `levelLE_iff`. Inclusion of the sets
   of realized tuple types at any commonly reached stage is equivalent
   to comparison of bounds. Transfer a cover for one direction and take
   an enumeration of a whole chart for the other.
2. At stabilization, transfer an unrooted occurrence to any requested
   copy of its root. This proves genericity. Conversely at a nonzero
   limit, name a cover after the finitely many relevant stamps are visible.
   Intersect the returned cover with the chosen target cover to obtain a
   match. This works between distinct models and for arbitrary tuples.
   `depth_iff_match_at_limit` is exact at every nonzero limit.
   [StableGeneric](VCSimpler/StableGeneric.lean) gives `rank_at_limit`.
   [Survivors](VCSimpler/Survivors.lean) gives `internal_iff_no_top`.
3. At height ξ, `lists_equal` transfers all extensions of a named closed
   chart with one more point move. To stabilize an arbitrary tuple, name
   a cover including a determining root, if there is one, and use that
   move to transfer determination. Thus `terminal_stable` needs ξ + ω
   in place of ξ + ω + ω.
4. [RankBridge](VCSimpler/RankBridge.lean) and
   [ScottClasses](VCSimpler/ScottClasses.lean) compare rank and reachability
   at any cut closed under addition of ω. At a nonzero limit of this kind,
   `rank_eq_cut_iff` tests rank by existence of a generic lift. A successor splits a type because
   a point departing at one cannot realize an incident weight of two.
5. [UncountableTower](VCSimpler/UncountableTower.lean) builds witnesses on
   a copy of ω₁ for **every** bound. Genericity and the level comparison
   now classify the processes directly. The earlier two-sided amalgamation
   argument in [Mutual](VCSimpler/Mutual.lean) remains available separately.

[Three](VCSimpler/Three.lean) proves the size bound ℵ₁ on every carrier.
[Descriptions](VCSimpler/Descriptions.lean) characterizes potential
isomorphism by a common stage and tag. The upper bound uses a last stage
below ω₂ plus a countable tag. For the lower bound, finite requests at a
fixed positive stage below ω₂ fit on an ω₁ schedule by coding whole charts.
The generic of bound zero at each successor stage suffices.

[TotalCount](VCSimpler/TotalCount.lean) gives a short proof of the fixed-rank
upper bound. For a process of rank δ the last stage ξ satisfies ξ ≤ δ ≤ ξ + ω.
If μ is the least possible ξ, all heights contributing to the rank are in
[μ, μ + ω], a countable interval. At any nonzero limit below ω₂, generics of
every bound already give the matching lower bound. This includes ω itself,
where an earlier height could also contribute.

[Segments](VCSimpler/Segments.lean) proves that truncating at any nonzero
limit stage identifies all models reaching it, and otherwise preserves
potential-isomorphism distinctions.

### Tuple degrees and elementary chains

[Degrees](VCSimpler/Degrees.lean) takes the smallest top grade of a
closed cover of a tuple. At any nonzero limit below ω₂, a receiver realizes
the tuple's back-and-forth type exactly when its bound reaches that grade.
`rkLe_iff` computes semantic implication of realization over all small
models reaching the level. Every natural degree occurs and every nonempty
lower set is realized. [CountableDegrees](VCSimpler/CountableDegrees.lean)
gets the same order by testing only countable models at countable limits.
It builds witnesses on ℕ by applying mathlib's Rasiowa–Sikorski lemma to
the same bounded finite conditions used in the construction on ω₁.

[PrimeChains](VCSimpler/PrimeChains.lean) proves a sufficient condition
for the unbounded generic. Each point must belong to images of receivers
with flat determining roots of arbitrarily large grade, under maps
preserving tuple types at the level. This includes an elementary union
with cofinally many such stages. The construction of the other limits
and the descriptive set theory of transition maps remain hand arguments.

[TupleMoves](VCSimpler/TupleMoves.lean) proves the abstract two-move
bound from v167, independently of the charts. A tuple relation with the
coordinate laws and one base over which extensions are compulsory
stabilizes after at most two refinements by finite tuple moves. The
identification of this hypothesis with isolation in a fragment and the
general existence proof for primes remain on paper.

### Colors at grade one

The variant in v168 §14 adds a color-conservation law on every grade-one
mask. Minimal traces see every color of that mask. The numerical row and
the definition of a lawful block stay unchanged.

* [OptionalMarks](VCSimpler/OptionalMarks.lean) proves that uniform
  protections can be switched independently.
  [ColoredSquare](VCSimpler/ColoredSquare.lean) checks conservation on
  every closed trace, including traces below the two input charts.
* [ColoredStrip](VCSimpler/ColoredStrip.lean) and
  [ColoredSpan](VCSimpler/ColoredSpan.lean) paste ordinary squares.
  [ProtectionRouting](VCSimpler/ProtectionRouting.lean) proves
  `Chart.Painted.amalgamate` for arbitrary named charts. It gives
  both requested protections with exact tests for minimality,
  the intersection on the root and the maximum grade at every projection.
* [Palette](VCSimpler/Palette.lean) classifies active palettes up to
  permutation by the sizes of the set and its complement. For a finite
  request only the first size matters. [ColorNames](VCSimpler/ColorNames.lean)
  proves that on a lawful reading with a surjective coloring satisfying
  the color law, prescribing names is equivalent to prescribing equality
  patterns for minimal one-point requests.
* [Intervals](VCSimpler/Intervals.lean), [ColorFork](VCSimpler/ColorFork.lean)
  and [ColorCost](VCSimpler/ColorCost.lean) give two intervals at any
  positive stage. The endpoints generate the interval. Each interval
  has r surviving colors, and a joint realization over the first
  endpoint needs exactly r+1. The lower bound allows extra intersections.
  [ColoredDegrees](VCSimpler/ColoredDegrees.lean) computes implication
  of the finite permission tests across all bounds and proves failure
  for every principal list of positive grade-one support.

The colored proofs use the actual charts and readings with a separate
color function. The new sentence's syntax and identification of its
models, passage to all named receiver levels, identification of the
finite tests with limit types, and the application to Larson's question
remain hand proofs. The spectrum and minimality theorems above concern
the original sentence.

### Earlier bases and exceptional lists

[FirstBase](VCSimpler/FirstBase.lean) works in the original receivers
on arbitrary carriers. For a finite closed root, `EarlierBase` asks that
each finite closed extension have a cover whose lower diagram forces
agreement on the extension at every depth over the root. At the preceding
stage this holds exactly when the root determines the successor receiver
and contains a new departure. The file also proves the existence criterion
and excludes earlier bases in receivers admitting a further successor.

The other v169 results are independent implications with explicit inputs.

* [RowCost](VCSimpler/RowCost.lean) uses two copies of one extension to
  show why a low has to remain visible on a minimal trace.
* [ListDescent](VCSimpler/ListDescent.lean) traces an omission through
  two tables with attainable upper bounds and finite positive witnesses.
  It gives either approximation by strict sublists or a missing joint
  diagram. [CutImitation](VCSimpler/CutImitation.lean) derives imitation
  from the transfer properties of an anchor in a pointed model.
* [JointTrace](VCSimpler/JointTrace.lean) proves the obstruction to
  separate tests, even allowing extra tests that transfer over proper
  faces. A directed cover by proper lower sets gives a cofinal half graph.
* [OneDiagram](VCSimpler/OneDiagram.lean) proves `diagram_or_profiles`.
  Given simultaneous matches for finite sets of columns, a diagram for
  each match covering its columns, and a missed upper cone in every
  individual row, a half graph occurs either for one diagram or in
  membership in the matching lists.

Identifying the earlier-base property with existential orbit tests in
the manuscript, counting first bases, constructing pointed generics,
and obtaining the transfer and comparison hypotheses from their tuple
codes are hand arguments. These modules do not assume a solution to
the general three-model question.

### What is visible a step earlier?

The v170 calculations separate a half graph from a positive comparison
that puts every lower tuple before every marked tuple.

* [EarlyTest](VCSimpler/EarlyTest.lean) gives the largest positive comparison
  under equality and witness packing. It characterizes separation by
  excluding reversals, with a single reversed pair under finite refinement.
* [Rejection](VCSimpler/Rejection.lean) uses the first marks to test candidates
  at the second step. Packing witnesses gives monotonicity. The attainable
  bounds give detection or approximation by strict sublists.
  [TwoMarks](VCSimpler/TwoMarks.lean) derives two matrix alternatives using
  the indicated imitation and packing inputs. With simultaneous finite
  matches, the matrix can be tied to a missing diagram or to profile
  membership in the generic.
* [PairCut](VCSimpler/PairCut.lean) works directly with the ternary bits,
  colors and ordered pair positions of the five-model example. On a common
  atomic table, inclusion of finite extension lists is exactly reverse
  inclusion of genuine vertex sets. All atomic values at a genuine singleton
  are forced, including the diagonal bit. The file also checks failure of every
  positive separator given the two placements and the extension rules.
  [ThreeVertices](VCSimpler/ThreeVertices.lean) verifies the three-vertex
  reversal with its two finite boundaries and strict list inclusion.

The interpretation of the abstract hypotheses in tuple codes, the optional
extra parameters and subsequence refinements, and the construction of the
placements, countable models and rank census are hand proofs.

### Hidden filters and limits of embeddings (v171)

[ExactSplit](VCSimpler/ExactSplit.lean) works in the actual receivers.
Once every stamp of an enumerated closed donor is visible at β, its
minimality over the fixed root is equivalent to rigidity from β onwards.
If it is nonminimal, the replacement over that root can be requested as
a minimal donor and first differs at β + 1. The comparison here is
TauCeti's single-point BFEquiv. The proof reuses the delayed block of
[FirstBase](VCSimpler/FirstBase.lean).

[BoundedCells](VCSimpler/BoundedCells.lean) proves pointed uniqueness for
arbitrary countable relational structures at a nonzero limit. Only one
model needs comparison cutoffs for its one-point extensions over each
tuple containing the parameters. Each earlier comparison cell can have
its own cutoff. This uses TauCeti's single-point back-and-forth and its
isomorphism theorem for countable structures.

The following files check independent steps of the general argument.

* [FilterRows](VCSimpler/FilterRows.lean) proves that the two ceilings
  commute under interpolation. Given amalgamation of individual later
  configurations, the joint row has exact images and is the greatest
  monotone assignment respecting both sides.
* [ListSandwich](VCSimpler/ListSandwich.lean) characterizes transfer of
  existential upper bounds by inclusion of lists. Given finite copying,
  a failed transfer produces approximation by strict sublists over the
  original witness.
* [ReturnMaps](VCSimpler/ReturnMaps.lean) proves an exact criterion for
  a coherent witness on a tail of every path of composable moves.
  Witness names are countable. The marked states need no orbit bound.
  [SurvivingBounds](VCSimpler/SurvivingBounds.lean) checks the finite
  positive test at the union, reduction of a finite set of candidates
  under no reentry, and failure of testing only stationary returns.
* [LateSplit](VCSimpler/LateSplit.lean) uses the existing two-move theorem
  to extract a shortest nonisolated tuple from instability after two
  refinements. Given single-copy approximation and isolation in the copy,
  it constructs a comparison matrix with any required lower bounds on
  its depths.
* [MarkedDiagram](VCSimpler/MarkedDiagram.lean) packs one diagram using
  one mark per step. If this fails, a partial chain exhibits a list
  approximated from below. Its input is the one-step bound with any
  finite positive demands.

The prime existence argument, the application of the moving-state
criterion to direct limits, and the production of comparison bounds
from thinness remain manuscript arguments. The external hidden-filter
census and graph reductions are outside this formalization.

### Scope

The Lean statements use TauCeti's single-point back-and-forth, potential
isomorphism for full processes, and equality of realized tuple levels for
initial segments. Paper II ends with a detailed scope statement. Hand proofs
include the arbitrary linear-order construction, genericity after appending
the bounded last block, the full individual rank tables, finite-tuple
variants, topology and multiplicity of processes, and the effective tree
bound, oracle programs and index-set results. The ℵ₂ count is for potential-isomorphism
classes. Multiplicity counts actual isomorphism types within one such class.

## Verification

The manifest pins TauCeti and mathlib for Lean 4.37.0-rc2.

For an independent statement of the spectrum theorem, run
`bash comparator/check.sh`. The [Comparator guide](comparator/README.md)
describes the Palomar reference, kernel checks and negative tests.

```sh
lake build VCSimpler.Spectrum
lake build
lake env lean scripts/ProofSize.lean
PROOF_FIRST=VCSimpler.not_vaughtConjecture lake env lean scripts/ProofSize.lean
PROOF_FIRST=VCSimpler.Reading.forest_classifies lake env lean scripts/ProofSize.lean
PAIRS_FIRST=1 lake env lean scripts/ProofSize.lean
PROCESS_FIRST=1 lake env lean scripts/ProofSize.lean
wc -l VCSimpler.lean VCSimpler/*.lean | tail -1
```

[ProofSize](scripts/ProofSize.lean) follows constants used in theorem types and
proofs through local modules. Each source line in the union of their declaration
ranges counts once. External libraries and declarations without recorded
ranges contribute no lines. This measures the dependencies of the proofs
as written. Importing the whole library does not charge unrelated results
to the spectrum.

The first group gets its standalone count. Subsequent groups add only lines
not yet counted. Use `PROOF_FIRST` with any fully qualified audited name to
measure that declaration first. `PROCESS_FIRST=1` puts the process count first
and `PAIRS_FIRST=1` moves the stopping tests ahead of the Scott counts.
The same target list drives both the line count and the axiom check. The
script fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`.

At the Paper I commit `0a00af1`, the audit gives **3,948** local lines for the spectrum alone,
5,349 with the Scott counts and 6,373 across all 57 audited targets.

With Paper II, the spectrum still uses **3,948** local lines. Measured alone,
`forest_classifies` uses **5,373**. The union across all **183** audited
declarations uses **10,627**. Comparator checks the independent Paper I
spectrum statement. The Lean audit covers the additional targets.

For comparison, the earlier audits gave the following counts.

| Local source lines | v163 (`95b5fd7`) | v165 |
| --- | ---: | ---: |
| Spectrum alone | 3,971 | 3,952 |
| TauCeti refutation alone, including the spectrum | — | 3,957 |
| Process count alone | 4,563 | 4,780 |
| Spectrum and three Scott counts at ω₁ | 5,071 | 5,294 |
| Same plus stopping tests | 5,170 | 5,430 |
| Same plus rooted one-point criterion and cut comparisons | 5,241 | 5,453 |
| Same plus all finite rooted requests and resolved lifts | — | 5,472 |
| Same plus size, descriptions, segments and total count | — | 5,966 |
| Union of all 46 axiom-checked targets | — | 6,013 |
| Entire library including imports, comments and blanks | 7,763 | 8,511 |

On the v167 branch generalizing the sample construction adds 2 lines,
tuple degrees and ideals add 81, pointed chains add 58 and countable
witnesses add 100. The general two-move bound adds 72 lines.
Those 59 targets used 6,326 lines in v167, with 3,952 for the spectrum.

In v168 the concentration proof brings the original spectrum path to
3,948 local lines. The first 59 targets use 6,322. The explicit minimality
theorem adds 3 lines and the color theorems add 970. The 79 audited
targets together use 7,295 local lines. All counts exclude TauCeti and
mathlib and use the same declaration-range method.

In v169 the original spectrum still uses 3,948 local lines. The earlier
base results add 279 lines to the previous union. The row, list and cut
results add another 399. All 95 audited targets together use 7,973 lines.

In v170 the spectrum path is unchanged. The comparison criterion adds 53
lines, rejection adds 86, the ordered pair tables add 145 and the two-mark
argument adds 62. The three-vertex example adds 44. The 110 audited
targets use 8,363 local lines in total.

In v171 the spectrum still uses 3,948 local lines. The 19 additional
targets add 558 lines to the audited union, giving 8,921 across 129 targets.
The breakdown is 61 for filter rows, 184 for moving parameters, 99 for
late comparisons, 73 for splitting in receivers, 52 for packing diagrams,
33 for upper bounds on lists and 56 for pointed uniqueness.

The standalone spectrum went from 4,159 local lines at `3999b93` to
4,123, 4,133, 3,975, 3,971 and 3,952 at the heads of PRs #1 through #5.
To reproduce the series, run the same counter in each built checkout with
`git show e1c5759:scripts/ProofSize.lean | lake env lean --stdin`.
The standalone process count now includes the finite request test used in
the tighter stabilization bound. The stopping test uses the pair-weight
theorem at every level, including terminal levels.
