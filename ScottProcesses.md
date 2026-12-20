# Scott processes in the two constructions

The [infinitary sentence σ](VCSimpler/Spectrum.lean) and the
[first-order graph theory T](VCSimpler/FO/DecidableFirstOrderCounterexample.lean)
each have exactly ℵ₁ many countable models up to isomorphism and no nonempty
perfect family of pairwise nonisomorphic countable models. Their Scott
processes differ even at the first infinite rank. The sentence σ uses
$L_{\omega_1,\omega}$, allowing countable conjunctions and disjunctions.
The axioms of T are finitary and use only graph adjacency.

This guide counts **realized** processes. Every process counted here comes
from a model of the indicated sentence or theory. Its underlying set
is its **carrier**. The
[Lean index](scripts/ScottGuide.lean) pairs the statements for the two
constructions. After `lake build`, run
`lake env lean scripts/ScottGuide.lean`.

[Definitions](#what-is-counted) · [Counts by rank](#counts-at-a-specified-rank) ·
[Initial segments](#initial-segments-and-their-extensions) · [Fixed cardinalities](#fixing-the-size-of-the-model) ·
[Deletion](#from-deletion-to-ranks) · [Graph proofs](#how-the-graph-counts-are-proved)

## What is counted

Compare two finite tuples of the same length, possibly in different
models of the same language. Write (M, a) ≡<sub>β</sub> (N, b) for agreement at
**back-and-forth depth** β. We use one element per move.

* At depth zero the tuples agree on all atomic formulas, including equality.
* At β + 1 they agree at depth zero, and every choice of one more element in
  either model has a reply in the other giving agreement at depth β.
* At a nonzero limit they agree at every smaller depth.

The **depth-β type** of a tuple is its equivalence class under this
relation. The **level** of M at β lists, for each finite arity including
zero, the set of depth-β types realized in M. It suffices to list
injective tuples, since the equality pattern restores repeated entries.
See the [chart levels](VCSimpler/ProcessLevels.lean) and
[graph levels](VCSimpler/FO/GraphLevels.lean).

Two models are **potentially isomorphic** if there is a family of finite
partial isomorphisms containing the empty map such that every map in the
family extends within it over any one element on either side.
Equivalently, the empty tuples agree at every ordinal depth. We count
one **full Scott process** per potential-isomorphism class. On countable
models this is exactly one per isomorphism class. On larger models a
single process can have many nonisomorphic realizations.

### Two ranks of one process

Fix a model M. The **tuple rank** r<sub>M</sub>(a) is the least β such
that every tuple b **in M** agreeing with a at β agrees with it at every
depth. This definition uses back-and-forth equivalence even when M is
uncountable, where such equivalence need not imply that an automorphism
of M carries a to b.

The **process rank** r and the **internal Scott rank** s are

$$
r(M)=\sup_a r_M(a),\qquad s(M)=\sup_a\bigl(r_M(a)+1\bigr).
$$

Here a ranges over all finite tuples. The rank r is the least β for which
passing from β to β + 1 separates no further tuples within M.
If some tuple attains the supremum r, then s = r + 1. Otherwise s = r
and r is a limit. Both ranks depend only on the process.

Lean uses two equivalent ways to store the full information. For σ,
[at fixed rank r](VCSimpler/ProcessLevels.lean) it stores levels through
r + 1 inclusive. For T, [the graph process](VCSimpler/FO/GraphProcesses.lean)
stores r and levels through r inclusive. In each case equality of the
records is equivalent to potential isomorphism within the construction.

## Counts across all model sizes

Write ω, ω₁ and ω₂ for the first infinite ordinal and the first two
uncountable initial ordinals. Their cardinalities are ℵ₀, ℵ₁ and ℵ₂.
Write ℕ = {0, 1, …}, 𝔠 = 2<sup>ℵ₀</sup> for the continuum and μ⁺ for
the successor cardinal of μ. No continuum hypothesis is assumed.

| What is counted | Infinitary σ | First-order T |
| --- | ---: | ---: |
| All full processes | [ℵ₂](VCSimpler/TotalCount.lean) | [𝔠⁺](VCSimpler/FO/FaceStageCountExact.lean) |
| Full processes of countable rank | [ℵ₁](VCSimpler/CountableProcess.lean) | [ℵ₁](VCSimpler/FO/GraphProcesses.lean) |
| Initial segments of length ω₁ | [ℵ₁](VCSimpler/Segments.lean) | [ℵ₁](VCSimpler/FO/GraphSegmentCount.lean) |
| Such segments coming from processes with r ≥ ω₁ | [1](VCSimpler/SegmentFibres.lean) | [ℵ₀](VCSimpler/FO/GraphHighSegments.lean) |
| Extensions of each segment in the preceding row | [ℵ₂](VCSimpler/SegmentFibres.lean) | [𝔠⁺](VCSimpler/FO/GraphSegmentFibres.lean) |

### Counts at a specified rank

For **σ** put μ = ℵ₁. For **T** put μ = 𝔠. Read each column with its
own μ. In either convention the possible ranks are exactly the infinite
ordinals of cardinality at most μ. In particular σ allows all ranks
from ω up to, but excluding, ω₂.

| Rank ξ | σ with r = ξ | T with r = ξ | σ with s = ξ | T with s = ξ |
| --- | ---: | ---: | ---: | ---: |
| ω | ℵ₀ | ℵ₀ | ℵ₀ | 1 |
| Infinite successor in range | ℵ₀ | ℵ₀ | ℵ₀ | ℵ₀ |
| Limit above ω in range | ℵ₀ | ℵ₀ | 1 | ℵ₀ |
| Outside the indicated range | 0 | 0 | 0 | 0 |

The [infinitary rank counts](VCSimpler/RankSpectrum.lean) and
[graph rank counts](VCSimpler/FO/FaceTailMarginal.lean) count each rank
separately. To impose **both** ranks, use the next table.

| Pair (r, s), with r in range | Infinitary σ | First-order T |
| --- | ---: | ---: |
| (ω, ω) | ℵ₀ | 1 |
| (r, r) for a limit r above ω | 1 | ℵ₀ |
| (r, r + 1) | ℵ₀ | ℵ₀ |
| Any other pair | 0 | 0 |

See [`joint_rank_spectrum`](VCSimpler/JointRankSpectrum.lean) and
[`joint_counts`](VCSimpler/FO/FaceTailSpectrum.lean).
For example, at r = ω₁ both constructions have ℵ₀ processes. For σ,
[the terminal grade](VCSimpler/ProcessCount.lean) indexes them by
ℕ ∪ {∞}. Only [grade zero](VCSimpler/InternalCount.lean) has s = ω₁.
For T there are already [ℵ₀ processes with s = ω₁](VCSimpler/FO/FaceStageSpectrum.lean)
and another ℵ₀ with s = ω₁ + 1. At the other end of the spectrum the
unique graph process with s = ω is the [prime model’s process](VCSimpler/FO/InternalProcessCount.lean).

### Initial segments and their extensions

An **initial segment of length δ** records the levels at all depths
β < δ. A full process **extends** it if it has those levels, even if
it stabilized before δ. Here δ is any **nonzero limit ordinal**.
Two models have the same segment exactly when their empty tuples agree
at depth δ. To compare n-tuples at depth β, start at β + n < δ and play
the n entries. The converse uses arity zero.

Call a segment **high** if at least two full processes extend it.
Every other realized segment has exactly one extension.

* For σ, a segment is high exactly when deletion reaches δ. All such
  models have the [same segment](VCSimpler/Segments.lean).
  For δ > ω this is equivalent to r ≥ δ. At δ = ω, models that
  stop after finitely many rounds have r = ω but their segments
  already determine their full processes.
* For T, a segment is high exactly when r ≥ δ. At δ = ω all models
  have the same segment by completeness. Above ω, two high segments
  [agree exactly when their unused counts agree](VCSimpler/FO/GraphLimitAgreement.lean).
  A **center** is a graph vertex in at least two triangles. The graph
  defines an auxiliary structure on the centers with countably many
  named sorts. A center outside all these sorts is **unused**. The
  **unused count** u records their number, with ∞ for any infinite number.

In the table, d is the cardinality of δ. The counts include all carriers.

| At length δ | Infinitary σ | First-order T |
| --- | ---: | ---: |
| All segments at δ = ω | ℵ₀ | 1 |
| All segments at δ > ω | min(d, ℵ₂) | min(d, 𝔠⁺) |
| High segments at δ = ω | 1 | 1 |
| High segments at δ > ω | 1 if d ≤ ℵ₁, else 0 | ℵ₀ if d ≤ 𝔠, else 0 |
| Full extensions of each high segment | ℵ₂ | 𝔠⁺ |

See the [infinitary counts](VCSimpler/LimitSegments.lean),
[realized levels](VCSimpler/LimitSegmentsLevels.lean),
[graph counts](VCSimpler/FO/GraphLimitSpectrum.lean) and
[graph extension counts](VCSimpler/FO/GraphLimitCounts.lean).

**Each high segment has exactly one extension of least internal
rank, and that rank is δ.** For [σ](VCSimpler/LimitSegmentMinimum.lean)
this extension exhausts the model in δ rounds. For
[T](VCSimpler/FO/GraphLimitMinimum.lean) it is the prime model’s process
at ω. At later limits the unused count selects the extension.
For example, at δ = ω₁, σ has one high segment and T has ℵ₀. Each
of these graph segments has 𝔠⁺ extensions, just one with s = ω₁.

## Fixing the size of the model

Each entry counts full processes represented on a carrier of size κ.

| Infinite κ | Infinitary σ | First-order T |
| --- | ---: | ---: |
| ℵ₀ | ℵ₁ | ℵ₁ |
| ℵ₁ | ℵ₂ | ℵ₂ |
| Greater than ℵ₁ | 0 | min(κ, 𝔠)⁺ |

**The least size of a model realizing a given full process is |r|.**
The least size realizing its segment of nonzero limit length δ is
**min(|r|, |δ|)**. Every larger size is possible up to ℵ₁ for
[σ](VCSimpler/LimitSegmentCarrier.lean), and without an upper bound for
[T](VCSimpler/FO/MinimumCarrier.lean). Thus a process has a countable
representative exactly when r < ω₁, equivalently s < ω₁.

For T one can choose a [minimum-size induced subgraph](VCSimpler/FO/MinimumCarrier.lean)
inside the given model and include any prescribed set of at most |r|
vertices. At stabilization there are at most |r| classes of tuples
in each finite arity. The proof [codes tuples of centers](VCSimpler/FO/CenterTupleBound.lean)
by finite diagrams and deletion records, then
[adds the triangles](VCSimpler/FO/GraphTupleBound.lean) needed for graph
tuples. Closing under witnesses for these classes gives the
[smaller model](VCSimpler/FO/CarrierReduction.lean).

For σ on ℵ₀, use μ = ℵ₀ in both rank tables. On ℵ₁ all processes
occur. For T use [μ = min(κ, 𝔠)](VCSimpler/FO/FaceTailSpectrum.lean).
Every high graph segment realized on this carrier has
[μ⁺ extensions there](VCSimpler/FO/GraphLimitCounts.lean).

### Isomorphism classes within a process

A model is **rigid** if its only automorphism is the identity. On a
countable carrier each represented process gives one isomorphism
class. On an uncountable carrier of size κ, **each represented process
gives exactly 2<sup>κ</sup> isomorphism classes**, even if we count only
rigid models.

* For σ, [every process has this many rigid realizations on ℵ₁](VCSimpler/EveryClass.lean).
* For T, [the count is 2<sup>κ</sup> when |r| ≤ κ and zero otherwise](VCSimpler/FO/MinimumCarrier.lean).

## From deletion to ranks

The two constructions use related deletion rules. For σ the points
are the elements of the model. For T we apply the rule to an infinite
system of surviving hyperedges, described below. Every finite set of
points lies in a finite **chart** for σ or **block** for T. The **closed subsets**
form a family containing the empty set, the whole set and all singletons,
closed under intersection. Restriction to a closed subset gives a
chart or block with the inherited data.

Each subset B has a nonnegative integer **grade** and a **row** assigning
a positive integer to each point of B. The empty set has grade zero.
For a nonempty B the grade equals the largest row entry in σ and can be
larger in T.

Start with all points active. In each chart or block use the grade and
row of its currently active subset. Let K be the supremum of these
grades. For each active point x let b(x) be the supremum of its entries
over all charts or blocks containing it. Both suprema take values in
ℕ ∪ {∞}.

* If K is finite or every b(x) is infinite, stop.
* Otherwise remove all x with finite b(x), recording the round and
  the time b(x) for each. At a limit take the intersection of the
  earlier active sets.

The **deletion height** α is the number of completed rounds. The height
and terminal data constrain both r and s. See the
[infinitary successor rule](VCSimpler/CanonicalReceiver.lean),
[limits](VCSimpler/LastStage.lean) and
[graph system rule](VCSimpler/FO/UnsignedSystems.lean).

### Infinitary sentence σ

In each [chart](VCSimpler/Profile.lean), a closed set of size at least
two has exactly two maximal proper closed subsets, each obtained by
removing one point. A chart also gives a partial order on all subsets.
A **thinning** of B is a set W with W ≤ B in this order. It is
**strict** if W ≠ B. A finite closed chart A is
[**determining**](VCSimpler/Determining.lean) at a stage if, in every
chart containing A, no strict thinning of the active set retains all
active points of A.

For countable models, the [complete code](VCSimpler/ModelCode.lean)
consists of the countable height α and one of the following terminal
records. The [census](VCSimpler/Census.lean) gives exactly one
isomorphism class per allowed code.

| Terminal case | Record | Allowed values |
| --- | --- | --- |
| Every finite labelled extension of final grade at most K occurs over its given closed base | K | ℕ ∪ {∞}, with 0 allowed only if α > 0 |
| There is a determining chart of positive active grade | Its active grade j and whether the active row is constant | Positive integer j, with a nonconstant row allowed only if j ≥ 2 |

A labelled extension must obey the chart laws and keep the base labels
exactly, including both departure rounds and times and which points
are still active. The final grade is the grade of the active subset.
In the first case we call the model **generic** at that stage.

At [finite deletion height](VCSimpler/RankSpectrum.lean), r = s = ω.
At infinite height α the [terminal record gives both ranks](VCSimpler/DeterminingOffset.lean).

| Terminal data at infinite α | r | s |
| --- | --- | --- |
| Generic with K = 0 at a limit α | α | α |
| Generic in every other case | α | α + 1 |
| Positive determining grade | α + 1 | α + 2 |

In the last row, one move beyond α detects the limiting entries on
a closed tuple and whether the tuple is determining. These data suffice
to match two determining covers over the tuple. The extra depth is
independent of the grade and of whether the row is constant.

There is also a [directed forest invariant](VCSimpler/ForestIso.lean)
for countable models. Give each point its singleton grade. On closed
pairs put an [arrow](VCSimpler/Arrows.lean) from y to x if the grade
of y is one greater than that of x and no thinning retains y alone.
Put a [link in both directions](VCSimpler/Links.lean) if the two
singleton grades and the pair grade are equal and each singleton is an
allowed thinning. The underlying undirected graph is [acyclic](VCSimpler/PaperII.lean). Two
countable models are isomorphic exactly when these directed graphs
are isomorphic.

### First-order graph theory T

The only symbol of T is adjacency. On the centers, the graph defines
an auxiliary structure described by five groups of axioms.

* **S1** gives a dense linear order with increasing thresholds t₀, t₁, …
  and a tree with a marked ball of nodes at each level. Nodes in a ball
  agree up to the specified similarity threshold. Parents of marked
  nodes are marked.
* **S2** assigns weights to distinct pairs of vertices in the hypergraph
  at each level. A finite vertex set has [weight](VCSimpler/FO/AuxiliaryWeights.lean)
  equal to the maximum pair weight, with default t₀. It is **light**
  if its weight is t₀.
* **S3** gives finite blocks of hyperedges on light vertex sets, with
  grades and rows. A subfamily is closed when it contains every edge
  on its vertex union. [Admissibility](VCSimpler/FO/UnsignedAdmission.lean) is recursive.
  Proper subblocks must be admissible. If A ⊆ E are subblocks of F
  with E proper, every admissible extension D of A with the same
  grade as A and fewer points than E must embed into F fixing A.
* **S4** gives each node above the first level a partial map from the
  preceding level’s hyperedges to its own. These maps respect the
  block data and cannot increase weights.
* **S5** requires the permitted extensions of finite closed diagrams,
  ignoring the marks.

In a **path model** the thresholds are cofinal in the order and there
is a unique infinite path of marked nodes. Follow its partial maps.
Keep hyperedges whose images exist forever and identify two if their
images eventually coincide. These **survivors** form a
[system of finite blocks](VCSimpler/FO/AuxiliarySystem.lean).
Passing from the auxiliary structure to the graph
[preserves both ranks from ω² onward](VCSimpler/FO/ExactRank.lean).
Among countable path models with infinite systems there are
[exactly ℵ₀ processes at each countable height](VCSimpler/FO/HeightProcesses.lean),
even after fixing the unused count u.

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

At a limit δ > ω the [criterion for reaching process rank δ](VCSimpler/FO/GraphLimitAgreementShift.lean)
is ω + 1 + α ≥ δ. For example, at δ = ω + ω this requires α ≥ ω.
At uncountable limits it requires α ≥ δ.

The proof compares [level-one representatives](VCSimpler/FO/WideRank.lean)
that depart in the same round at different times. Level n in the paper
has Lean index n − 1. Conversely, take tuples of centers that specify
finite blocks of survivors at a common level. For β ≤ α, if the tuples
agree to depth ω + 1 + β, the corresponding blocks can be matched
[preserving the labels before round β](VCSimpler/FO/ReadStage.lean).
One further move recovers the row at that round.
If deletion exhausts the system at a limit, the finitely many points
needed for any one tuple [disappear earlier](VCSimpler/FO/ReadBound.lean).

For the [upper bound](VCSimpler/FO/ReadBound.lean), a finite match that
respects the final data extends to every back-and-forth depth. The
[order correspondence](VCSimpler/FO/WideOrder.lean) grows with the match.
The two dense orders can even have different cardinalities.

## How the graph counts are proved

### The upper bound and the heights needed for equality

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
and together form a countable set. In fact,
[every exceptional rank r is below ω + ω](VCSimpler/FO/GraphLimitAgreement.lean).
For a countable representative with n survivors on a marked path,
[n extra moves](VCSimpler/FO/FiniteSurvivorBound.lean) give r ≤ ω + 1 + n.
In the [remaining cases](VCSimpler/FO/ExceptionalAnchor.lean) a finite tuple
suffices to specify the relevant marked nodes and the least upper bound
of the thresholds if it exists.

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

The construction starts with points called **generators**, each assigned
a round and time. The **face** on a finite set of generators is the
finite block built from them. Its **boundary** is the union of the faces
on proper subsets. The family is **coherent** when faces meet in the
face on the common generators and the data there agree. A point’s
**support** is the smallest set of generators whose face contains it.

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
still has order type α. The appended rounds supply provisional labels.
Deletion never reaches them. To see why, take any point left after α
rounds. [Choose a tail round](VCSimpler/FO/FaceTailTrace.lean) earlier
than all tail rounds on its finite support. Add arbitrarily many
generators labelled with time one in that round. Every round labelling
a point of a face also labels a generator of that face. Hence the points
present in this enlarged face at the beginning of the chosen round
are exactly those left after α rounds. The added generators
[raise the grade](VCSimpler/FO/FaceTailGrade.lean), and their prescribed
time forces the chosen point’s entry to attain that grade.
Thus [all remaining entries are unbounded](VCSimpler/FO/FaceTailHeight.lean).
Deletion stops at α with points left. The [resulting graph](VCSimpler/FO/FaceTailModel.lean)
has ranks (α, α + 1) for every uncountable α in range.

The [finite gluing argument](VCSimpler/FO/SupportRow.lean) starts with a
family of pieces with compatible overlaps and previously completed roots.
The pieces are ordered by which earlier pieces they require. A finite
**ideal** is a finite set of pieces containing all their predecessors.
The construction assigns [grades](VCSimpler/FO/SupportGrade.lean)
and rows on all such ideals simultaneously. On a retained face these give the block laws,
preserve the original pieces and respect the prescribed departure times.

[Counting the singleton generators](VCSimpler/FO/FaceHeight.lean) suffices
to bound each round's grade from below. In a coherent covering family
of admissible labelled faces, suppose every point is labelled in a
well-order and, for each round i and each positive integer m, some face
has at least m singleton pieces with label (i, 1) and no predecessors
in the diagram computing its grade. Then the deletion height is the
order type of the rounds and no points remain at the end.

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
from a single transversal. The maps preserve subblocks. For each
pair of edges, the weight of their vertex union cannot increase. Every finite set of points is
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
