# Scott processes in the two constructions

The [infinitary sentence](VCSimpler/Spectrum.lean) and the
[first-order graph theory](VCSimpler/FO/DecidableFirstOrderCounterexample.lean)
each have exactly ℵ₁ countable models up to isomorphism.
Their behavior on uncountable carriers differs. The infinitary sentence
bounds the size of the whole model. The graph theory bounds the size
of the system recovered along a marked path.

## What is counted

A **realized Scott process** records the back-and-forth types realized by
finite tuples in a model. Two models give the same process exactly when
they are potentially isomorphic, meaning they agree at every back-and-forth
depth. For countable models this is isomorphism. On an uncountable carrier
a single process can have many nonisomorphic realizations.

We use one element per move and atomic agreement at depth zero. Write
r<sub>M</sub>(a) for the least depth at which agreement with the finite tuple a
inside M implies agreement at every depth. The **process rank** and
**internal Scott rank** are respectively

$$
r(M)=\sup_a r_M(a),\qquad s(M)=\sup_a(r_M(a)+1).
$$

Thus r ≤ s ≤ r + 1. The upper value occurs exactly when some tuple
attains the supremum defining r. See the
[infinitary definitions](VCSimpler/ScottClasses.lean),
[process levels](VCSimpler/ProcessLevels.lean) and
[graph processes](VCSimpler/FO/GraphProcesses.lean).

## Infinitary sentence

Lean proves the [exact rank counts](VCSimpler/RankSpectrum.lean)
across all carriers. Each entry counts processes at the indicated rank.

| Rank ξ | r = ξ | s = ξ |
| --- | ---: | ---: |
| Finite | 0 | 0 |
| ω | ℵ₀ | ℵ₀ |
| Infinite successor below ω₂ | ℵ₀ | ℵ₀ |
| Limit strictly between ω and ω₂ | ℵ₀ | 1 |
| At least ω₂ | 0 | 0 |

For example, at process rank ω₁ the
[terminal grade](VCSimpler/ProcessCount.lean) gives a bijection with
ℕ ∪ {∞}. Only [grade zero](VCSimpler/InternalCount.lean)
has internal rank ω₁. All the other grades give ω₁ + 1.

There are [exactly ℵ₂ processes](VCSimpler/TotalCount.lean)
and [exactly ℵ₁ initial segments of length ω₁](VCSimpler/Segments.lean).
[Every model](VCSimpler/Three.lean) has size at most ℵ₁.
[Every process](VCSimpler/EveryClass.lean) has 2<sup>ℵ₁</sup> pairwise
nonisomorphic rigid realizations of size ℵ₁.

## First-order graph theory

On an infinite vertex set of size κ, put μ = min(κ, 𝔠), where
𝔠 = 2<sup>ℵ₀</sup>. For counts across all carriers take μ = 𝔠.
Under either convention the [exact counts by rank](VCSimpler/FO/FaceTailMarginal.lean)
are as follows.

| Rank ξ | r = ξ | s = ξ |
| --- | ---: | ---: |
| Finite | 0 | 0 |
| ω | ℵ₀ | 1 |
| Above ω and of cardinality at most μ | ℵ₀ | ℵ₀ |
| Of cardinality greater than μ | 0 | 0 |

Lean also computes the [joint counts](VCSimpler/FO/FaceTailSpectrum.lean).
Use `joint_counts_on` for a fixed infinite vertex set and
`joint_counts` for the total across carriers.

| Pair (r, s) | Number of processes |
| --- | ---: |
| (ω, ω) | [1, the process of the prime model](VCSimpler/FO/InternalProcessCount.lean) |
| (r, r) for a limit r above ω of cardinality at most μ | ℵ₀ |
| (r, r + 1) for infinite r of cardinality at most μ | ℵ₀ |
| All other pairs | 0 |

For example, on a vertex set of size ℵ₁ there are ℵ₀ processes with
ranks (ω₁, ω₁) and another ℵ₀ with ranks (ω₁, ω₁ + 1).

### Counts of processes and models

| Question | Answer |
| --- | --- |
| How many have countable rank? | [Exactly ℵ₁](VCSimpler/FO/GraphProcesses.lean). Only countably many lie below any fixed countable bound. |
| How many processes have r = s = ω₁? | [Exactly ℵ₀](VCSimpler/FO/FaceStageSpectrum.lean), already on any carrier of size ℵ₁. The construction varies the [number of centers outside the named sorts](VCSimpler/FO/UncountableAgreement.lean), counting all infinite sizes alike. |
| How many processes occur altogether? | [Exactly min(κ, 𝔠)⁺ on any infinite carrier of size κ, and 𝔠⁺ across all carriers](VCSimpler/FO/FaceStageCountExact.lean). |
| Does passing from the auxiliary structure to the graph change high ranks? | [Both ranks are preserved from ω² onward](VCSimpler/FO/ExactRank.lean). |
| How many models realize one process? | On every uncountable carrier of size κ where it occurs, [exactly 2<sup>κ</sup> up to isomorphism, even requiring rigidity](VCSimpler/FO/RigidSpectrum.lean). |

[Every infinite carrier](VCSimpler/FO/FaceCarrier.lean) realizes all the
countable-rank processes. The [finite-rank exclusion](VCSimpler/FO/GraphRank.lean)
follows from the lower bound ω on process rank.

### Deletion height

A **path model** has cofinal thresholds and an infinite path of marked
nodes. Follow the hyperedges carried forever along this path and
identify two when their images coincide. These **survivors** form a
[system of finite blocks](VCSimpler/FO/AuxiliarySystem.lean). The
[deletion height](VCSimpler/FO/UnsignedSystems.lean) counts the rounds
before the deletion process stops. It is a separate invariant from either
tuple rank. Among countable path models with infinite systems there are
[exactly ℵ₀ processes at each countable height](VCSimpler/FO/HeightProcesses.lean),
even after fixing the number of centers outside the named sorts.

For path models with infinitely many survivors, on carriers of any size,
[four invariants classify the processes](VCSimpler/FO/WideClassification.lean).
They are the height α, the number of centers outside the named
sorts, the supremum K of the terminal grades, and whether a remaining
point has limiting entry strictly below K. Call such an entry **low**.
Count all infinite numbers of unused centers alike.

We can [vary the unused count](VCSimpler/FO/FaceGraph.lean)
on the same carrier while preserving the entire survivor system.
For an infinite system this keeps both ranks fixed. Thus every such
model witnesses exactly ℵ₀ processes on its carrier with its
pair of ranks, and exactly ℵ₀ at its deletion height.

Put ρ = ω + 1 + α, using ordinal addition in this order. The
[exact rank formulas](VCSimpler/FO/WideRankFormula.lean) are

| Terminal data | r | s |
| --- | --- | --- |
| K = 0 and α a nonzero limit | ρ | ρ |
| No low entry, all other cases | ρ | ρ + 1 |
| A low entry | ρ + 1 | ρ + 2 |

The proof compares [level-one representatives](VCSimpler/FO/WideRank.lean)
that depart in the same round at different times. Level n in the paper
has Lean index n − 1. Conversely, for β ≤ α, a graph
comparison through depth ω + 1 + β [recovers the labels](VCSimpler/FO/ReadStage.lean)
before round β. One more move reads the row at that round.
If deletion exhausts the system at a limit, the finitely many points
needed for any one tuple [disappear earlier](VCSimpler/FO/ReadBound.lean).

For the [upper bound](VCSimpler/FO/ReadBound.lean), a finite match that
respects the final data extends to every back-and-forth depth. The
[order correspondence](VCSimpler/FO/WideOrder.lean) grows with the match.
The two dense orders can even have different cardinalities.

### Counting processes on infinite carriers

On a carrier of size κ,
[Lean proves](VCSimpler/FO/SurvivorBound.lean) that the survivor system has
size at most min(κ, 𝔠) and a unique stopping ordinal
α with |α| ≤ min(κ, 𝔠).
Color each pair of survivors by a level at which both edges are light
together. A monochromatic set of color n has at most n elements.
The Erdős–Rado theorem bounds the number of survivors by the continuum.
Every continuing round removes a different point.

[At most ℵ₀ processes](VCSimpler/FO/WideMultiplicity.lean)
occur at any fixed ordinal rank, for either convention. Indeed, the
rank formulas allow only finitely many heights at a given rank.
At each height the four invariants have only countably many values.
[All the exceptional processes](VCSimpler/FO/WideCountExceptional.lean),
including those with finite survivor systems, have countable representatives
and together form a countable set.

[Both ranks](VCSimpler/FO/WideMultiplicityBounds.lean) are strictly below
the initial ordinal of min(κ, 𝔠)⁺. Thus the
[number of processes](VCSimpler/FO/WideCount.lean) is at most
min(κ, 𝔠)⁺ on carriers of size κ, and at most
𝔠⁺ across all carriers.

For the reverse inequality, [every height α with |α| ≤ min(κ, 𝔠)](VCSimpler/FO/FaceStageCountExact.lean)
occurs on the given carrier with infinitely many survivors.
Each such height contributes exactly ℵ₀ processes. Distinct heights
give disjoint sets of processes, and there are min(κ, 𝔠)⁺ such ordinals.
A carrier of size 𝔠 therefore suffices for the global lower bound.

### Systems of prescribed deletion height

For **every infinite ordinal α**, [Lean constructs a system](VCSimpler/FO/FaceUnionHeight.lean)
of size |α| in which deletion stops at α with no points left. If |α| ≤ 𝔠,
[Lean also constructs a path of hypergraphs](VCSimpler/FO/FacePathHeight.lean)
whose surviving edges and finite tables recover a unique system of
that size and height.
[Realizing that path in a graph](VCSimpler/FO/FaceStageSpectrum.lean)
gives both ranks equal to α at every uncountable limit in this range.
In particular, at internal rank ω₁ the graph theory has ℵ₀ processes
where the infinitary sentence has one.

For the other rank pair, append the reverse of the natural numbers to α.
The [well-founded initial segment](VCSimpler/FO/FaceTailGenerators.lean)
still has order type α. Points labelled in the appended part survive.
Given such a point, [choose a round](VCSimpler/FO/FaceTailTrace.lean)
in the tail earlier than all tail rounds in its finite support. Add
arbitrarily many generators departing at time one in that earlier round.
They [raise the grade](VCSimpler/FO/FaceTailGrade.lean), and their early
departure forces the chosen point’s entry to attain that grade.
Thus [all remaining entries are unbounded](VCSimpler/FO/FaceTailHeight.lean).
Deletion stops at α with points left. The [resulting graph](VCSimpler/FO/FaceTailModel.lean)
has ranks (α, α + 1) for every uncountable α in range.

The [finite gluing argument](VCSimpler/FO/SupportRow.lean) starts with a
family of pieces with compatible overlaps and previously completed roots.
It assigns [grades](VCSimpler/FO/SupportGrade.lean) and rows on all finite
ideals simultaneously. On a retained face these give the block laws,
preserve the original pieces and respect the prescribed departure times.

[Counting the singleton generators](VCSimpler/FO/FaceHeight.lean) suffices
to bound each round's grade from below. In a coherent covering family
of admissible labelled faces, suppose every point is labelled in a
well-order and each round has arbitrarily many such generators on a
single face. Then the deletion height is the order type of the labels
and no points remain at the end.

[Completion](VCSimpler/FO/FaceCompletion.lean) adds the required copies
over a [provisional boundary](VCSimpler/FO/FaceBoundary.lean). The
[number of requests](VCSimpler/FO/FaceCompletionRequests.lean) at each
part size is bounded in terms of the current carrier size alone. Thus
we can [prescribe the size of a completed face](VCSimpler/FO/FaceBoundarySize.lean)
as a function of its number of generators, even for infinitely many
boundaries with different labels. Each new proper subblock
[meets the boundary in an old subblock](VCSimpler/FO/FaceCompletionParent.lean).
[Naming each new point](VCSimpler/FO/FaceBoundaryFresh.lean) by its
generating set and index keeps new points of different faces distinct.
[Singleton generators](VCSimpler/FO/FaceBoundarySeeds.lean) keep their
positions throughout completion. With compatible placements, [two
faces intersect](VCSimpler/FO/FaceBoundaryFamily.lean) in exactly the
face on their common generators and the labels agree there.

[Reindexing the pieces](VCSimpler/FO/FaceTransportCompare.lean) preserves
the grades and rows when it preserves the finite diagram and the relative
order of the rounds. Given [a coherent family indexed by finite sets of
generators](VCSimpler/FO/FaceFamilyAtlas.lean), the union forms a system.
The [height computation](VCSimpler/FO/FaceFamily.lean) applies directly
to such a family with the indicated labels and singleton pieces.

To [construct the coherent family](VCSimpler/FO/FaceUnionExistence.lean),
take countably many generators for each round. Build the face on a finite
set of generators after building all its proper subfaces. Compare two
such subfaces on their intersection. Their common pieces can have
different local numbers. [Giving each piece a common code](VCSimpler/FO/FaceUnionCodes.lean)
allows us to [combine the subfaces](VCSimpler/FO/FaceUnionCover.lean)
into a boundary. [Completing it](VCSimpler/FO/FaceUnionGrow.lean)
preserves every proper subface and assigns full support to the new points.

### Representing the family on successive levels

For at most 𝔠 generators, assign a different infinite binary
sequence to each generator. A **transversal** chooses one generator for
each occupied prefix of a fixed length. Every finite set of generators
[extends to a transversal](VCSimpler/FO/FaceTransversal.lean) once the
prefixes are long enough to distinguish its members.

Suppose a coherent family has strictly increasing face sizes mᵢ
depending only on the number i of generators, with m₀ = 0 and
m₁ = 1. For a face with at least two generators, assume each proper
subblock meets the union of the smaller faces in a subblock of one
of them. These [geometric conditions](VCSimpler/FO/FaceShapeTrace.lean)
suffice for the representations.
[Name each point](VCSimpler/FO/FaceShapeNames.lean) by its support in
prefix coordinates and its index in the smallest face containing it.
The [list of closed subsets](VCSimpler/FO/FaceShapeKey.lean) on that
support is independent of the remaining choices of generators. These
lists [supply the finite patterns](VCSimpler/FO/FaceShapeLevels.lean)
for all prefix lengths.

[One sequence of levels](VCSimpler/FO/FaceLevels.lean) represents
all transversals. At each sufficiently late level replace a distinguished
position for each prefix by the chosen generator. This gives the
[same hyperedge](VCSimpler/FO/FaceInstalled.lean) whenever two choices
agree on its support. Every light set of vertices
[sees exactly the induced edges](VCSimpler/FO/FaceCoordinates.lean)
from a single transversal. The maps preserve the subblocks and cannot
increase the weights of pairs. Every finite set of points is
[represented together at all sufficiently late levels](VCSimpler/FO/FaceSize.lean).

### Reading the system from the path

On this path alone, the [finite tables](VCSimpler/FO/FacePathTables.lean)
satisfy the light-set test of S3. Transport in S4 must account for
more than the edges we list. On a light union, [every edge supported
on the listed vertices](VCSimpler/FO/FacePathTransport.lean) maps to
one supported on the output vertices, and every such output edge has a
unique preimage there. The maps also preserve the grades and rows.

A run starts with an edge at any level and follows the maps forever.
[Identifying runs that eventually agree](VCSimpler/FO/FacePathLimit.lean)
gives exactly the prescribed points. For each finite set of classes,
choose representative runs. At all sufficiently late levels the set is
[closed precisely when](VCSimpler/FO/FacePathReadout.lean) its edges
include every edge on their vertex union. Listing any chosen edge first
reads its row entry and the grade. [These tests determine the system
uniquely](VCSimpler/FO/FacePathUnique.lean), independently of the representatives.

### Extending the path to a model

The [initial structure](VCSimpler/FO/FaceSeed.lean) satisfies S1–S4.
It has the required cardinality, a cofinal sequence of thresholds and
one marked node at each level.

[Every single S5 request](VCSimpler/FO/FaceStepFull.lean) over a
stage with the prescribed finite supports and tags can be met by
adding one point. For a node, compute the [mixed similarities](VCSimpler/FO/FaceStepSimilarityBest.lean)
using the finitely many common nodes. For a vertex,
[choose the mixed weights](VCSimpler/FO/FaceWeightFull.lean) separately.
The order stays fixed and the same finite laws hold at every height.

Give new vertices ordinals in order of introduction. Whenever a path
edge uses a new vertex, the largest ordinal on the edge strictly
decreases under the next defined map. This condition is preserved by
[one-point extensions](VCSimpler/FO/FaceRouteDescent.lean) and
[unions](VCSimpler/FO/FaceRouteLimit.lean). Thus every infinite run
eventually reaches the initial structure. In an extension satisfying
S5, every prescribed point has a level-one representative and the
[entire survivor system](VCSimpler/FO/FaceRouteSystem.lean) is the
one we started with.

To meet all the requests at once, [reserve one address](VCSimpler/FO/FaceStageSlot.lean)
for each finite formula and parameter tuple. There are enough addresses
in a second copy of the initial carrier, even for tuples that include
new elements. An occupied address must witness its own request.
[Unions of chains](VCSimpler/FO/FaceStageUnion.lean) preserve this
condition and the finite laws. At a maximal stage, any unmet request
would have a free address, so [one more point could be added](VCSimpler/FO/FaceStageExtend.lean).
Thus all the extension axioms hold. [Marking the balls about the original
path](VCSimpler/FO/FaceStageEnd.lean) completes the auxiliary model.
[Passing to the graph](VCSimpler/FO/FaceStageModel.lean) preserves
the survivor system and allows any desired number of unused centers.
