# vc-simpler

This Lean formalization follows the spectrum argument of draft v157 using the
one-point sentence `Coding.sentence` from v148. Import
[`VCSimpler.Spectrum`](VCSimpler/Spectrum.lean) for the two main theorems.
The full [`VCSimpler`](VCSimpler.lean) import adds the
[weighted pair test](#the-hierarchy-from-weighted-pairs) and
[Scott class counts](#scott-classes).

* `VCSimpler.finite_profile_spectrum` exhibits a countable relational language
  and an infinitary sentence with exactly ℵ₁ countable isomorphism types and
  no nonempty perfect family of pairwise nonisomorphic countable models.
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
   A departure at offset one forces the whole row on every cover containing
   it of grade greater than one. Taking arbitrarily high covers identifies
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
   type at depth α for models reaching α. TauCeti's `BFScattered.isThinOn`
   excludes a perfect family. Only the forward direction of the match theorem
   is needed here. [Exactness](VCSimpler/Exactness.lean) proves the converse
   for named closed tuples in the full library.

## The hierarchy from weighted pairs

On the remaining points, give each closed pair a weight at each endpoint
using that endpoint's entry in the pair's least row. The two weights can
differ. A point has a **peak** at d if an incident weight reaches d and
none reaches d + 1. An isolated point has no peak.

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

1. [RankBridge](VCSimpler/RankBridge.lean) shows that reaching ω₁ is
   equivalent to failure of stabilization at every countable depth.
   A further receiving successor would split two singleton types at ω₁.
   Thus a model of process rank ω₁ has a terminal lift there.
2. [Mutual](VCSimpler/Mutual.lean) gives a common extension minimal over
   both determining charts of equal top grade and matching row uniformity.
   Positive uniform rows use a common singleton. Nonuniform rows give a low
   on each side after appending one block, so projecting the amalgam forces
   both minimalities. [TerminalTag](VCSimpler/TerminalTag.lean) then discards
   the ordinal labels for the count. A determining root needs only its grade
   and uniformity, and a generic receiver needs only its grade bound.
3. [UncountableTower](VCSimpler/UncountableTower.lean) builds witnesses on
   a copy of ω₁ for every finite grade bound. [StableGeneric](VCSimpler/StableGeneric.lean)
   proves stabilization at ω₁. The available top singleton grades separate
   these witnesses under potential isomorphism.
4. [Survivors](VCSimpler/Survivors.lean) detects whether a tuple attains
   rank ω₁. A surviving top point suffices. If none survives, each tuple
   stabilizes at a countable depth and the empty root determines the model
   up to potential isomorphism.

## Verification

The manifest pins TauCeti and mathlib for Lean 4.37.0-rc2.

```sh
lake build VCSimpler.Spectrum
lake build
lake env lean scripts/ProofSize.lean
PAIRS_FIRST=1 lake env lean scripts/ProofSize.lean
wc -l VCSimpler.lean VCSimpler/*.lean | tail -1
```

[ProofSize](scripts/ProofSize.lean) prints the axioms of the main results and
follows constants used in theorem types and proofs through local modules.
Each source line in the union of their declaration ranges counts once.
External libraries and declarations without recorded ranges contribute no
lines. The default order counts the spectrum first, then the additional
lines used by the Scott counts, then the stopping tests. `PAIRS_FIRST=1`
swaps the last two groups so the spectrum plus the tests can be measured
independently of the Scott counts. The `wc` command counts the entire
library, including imports, comments and blank lines.

For a cross-check using the original counter from the parent PR, run
`git show 83cf3f7:scripts/ProofSize.lean | lake env lean --stdin` in the
built checkout.
