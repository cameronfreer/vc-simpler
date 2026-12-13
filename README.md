# vc-simpler

This is a Lean formalization of the spectrum construction in draft v148.
[VCSimpler.lean](VCSimpler.lean) proves the spectrum theorem and its consequence for Vaught's conjecture.
It also imports the [Scott class counts](#scott-classes) for the same sentence.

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
3. [Interlevel](VCSimpler/Interlevel.lean) extends a match across a whole
   finite tuple at the cost of one stage. Reapplying block lifting with
   the original cap keeps the root fixed and makes the survivors minimal.
   In the reverse direction [Probe](VCSimpler/Probe.lean) recovers offsets
   from two-point charts. [Exactness](VCSimpler/Exactness.lean) identifies
   TauCeti's depth-α back-and-forth test on a named closed tuple with matching
   its stage-α chart. This gives uniqueness of the lift on fixed points.
4. [TerminalAlternative](VCSimpler/TerminalAlternative.lean) shows how one
   omitted point forces whole capped rows to agree on sufficiently large
   covers. At bounded grade this gives a determining root. At unbounded grade
   the coherent rows yield a departure in the [canonical successor](VCSimpler/CanonicalReceiver.lean).
5. [TerminalCount](VCSimpler/TerminalCount.lean) counts the types at each
   height. [KnightDepth](VCSimpler/KnightDepth.lean) gives one back-and-forth
   type at depth α for all models reaching α. TauCeti's
   `BFScattered.isThinOn` excludes a perfect family.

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
lake build
lake env lean scripts/ProofSize.lean
wc -l VCSimpler.lean VCSimpler/*.lean | tail -1
```

[ProofSize](scripts/ProofSize.lean) reports the axioms for the spectrum,
the common extension theorem, rank comparisons and all three counts.
It follows the constants used by the spectrum theorem through local modules,
then reports the additional lines reached by the three Scott counts.
Overlapping declaration ranges count once.
External libraries and declarations without recorded ranges contribute no
lines. The `wc` command counts the whole library, including imports, comments
and blank lines. For revisions predating the Scott counts, run the spectrum audit in
the built checkout with `git show e1c5759:scripts/ProofSize.lean | lake env lean --stdin`.
