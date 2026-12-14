# vc-simpler

The separate [first-order paper](paper/finite_covers_first_order_v1.tex)
develops a transfer and a direct construction by finite covers.
Its [Lean guide](paper/finite_covers_lean.md) lists the proved lemmas
and the arguments that remain on paper.

The [standalone v172 paper](paper/finite_profiles_spectrum_v172.tex) gives a
14-page proof from finite profile systems. The Lean formalization develops
the one-point sentence `Coding.sentence`, its hierarchy, and the spectrum.
Import [`VCSimpler.Spectrum`](VCSimpler/Spectrum.lean) for the main results.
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

### Scope

The Lean statements use TauCeti's single-point back-and-forth, potential
isomorphism for full processes, and equality of realized tuple levels for
initial segments. The remaining manuscript results include the general
linear-order construction, the unweighted forest dictionary, the complete
terminal realization and individual rank tables, the finite-tuple variants,
the topology and multiplicity of processes,
and the degree and index-set results. The ℵ₂ count is for potential-isomorphism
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

The v172 audit gives **3,948** local lines for the spectrum alone,
5,349 with the Scott counts and 6,373 across all 57 audited targets.
The whole library has 8,948 lines including comments and blank lines.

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

The standalone spectrum went from 4,159 local lines at `3999b93` to
4,123, 4,133, 3,975, 3,971 and 3,952 at the heads of PRs #1 through #5.
To reproduce the series, run the same counter in each built checkout with
`git show e1c5759:scripts/ProofSize.lean | lake env lean --stdin`.
The standalone process count now includes the finite request test used in
the tighter stabilization bound. The stopping test uses the pair-weight
theorem at every level, including terminal levels.
