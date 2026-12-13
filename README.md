# vc-simpler

This is a Lean formalization of the spectrum construction in draft v148.
[VCSimpler.lean](VCSimpler.lean) proves two results.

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

## Verification

The manifest pins TauCeti and mathlib for Lean 4.37.0-rc2.

```sh
lake build
lake env lean scripts/ProofSize.lean
wc -l VCSimpler.lean VCSimpler/*.lean | tail -1
```

[ProofSize](scripts/ProofSize.lean) reports the axioms for both entry points.
It follows the constants used by the spectrum theorem through local modules
and counts the union of their source line ranges, counting overlaps once.
External libraries and declarations without recorded ranges contribute no
lines. The `wc` command counts the whole library, including imports, comments
and blank lines. To compare another revision, run the same script with
`lake env lean --stdin` in a built checkout of that revision.
