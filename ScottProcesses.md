# Scott processes in the two constructions

The [infinitary sentence](VCSimpler/Spectrum.lean) and the
[first-order graph theory](VCSimpler/FO/DecidableFirstOrderCounterexample.lean)
each have exactly $\aleph_1$ countable models up to isomorphism.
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
$r_M(a)$ for the least depth at which agreement with the finite tuple $a$
inside $M$ implies agreement at every depth. The **process rank** and
**internal Scott rank** are respectively

$$
r(M)=\sup_a r_M(a),\qquad s(M)=\sup_a(r_M(a)+1).
$$

Thus $r\le s\le r+1$. The upper value occurs exactly when some tuple
attains the supremum defining $r$. See the
[infinitary definitions](VCSimpler/ScottClasses.lean),
[process levels](VCSimpler/ProcessLevels.lean) and
[graph processes](VCSimpler/FO/GraphProcesses.lean).

## Infinitary sentence

Lean proves the [exact rank counts](VCSimpler/RankSpectrum.lean)
across all carriers. Each entry counts processes at the indicated rank.

| Rank $\xi$ | $r=\xi$ | $s=\xi$ |
| --- | ---: | ---: |
| Finite | 0 | 0 |
| $\omega$ | $\aleph_0$ | $\aleph_0$ |
| Infinite successor below $\omega_2$ | $\aleph_0$ | $\aleph_0$ |
| Limit strictly between $\omega$ and $\omega_2$ | $\aleph_0$ | 1 |
| At least $\omega_2$ | 0 | 0 |

For example, at process rank $\omega_1$ the
[terminal grade](VCSimpler/ProcessCount.lean) gives a bijection with
$\mathbb N\cup\{\infty\}$. Only [grade zero](VCSimpler/InternalCount.lean)
has internal rank $\omega_1$. All the other grades give $\omega_1+1$.

There are [exactly $\aleph_2$ processes](VCSimpler/TotalCount.lean)
and [exactly $\aleph_1$ initial segments of length $\omega_1$](VCSimpler/Segments.lean).
[Every model](VCSimpler/Three.lean) has size at most $\aleph_1$.
[Every process](VCSimpler/EveryClass.lean) has $2^{\aleph_1}$ pairwise
nonisomorphic rigid realizations of size $\aleph_1$.

## First-order graph theory

The following results are proved in Lean.

| Question | Answer |
| --- | --- |
| Which small ranks occur? | [No finite rank](VCSimpler/FO/GraphRank.lean). There are [exactly $\aleph_0$ processes at $r=\omega$](VCSimpler/FO/OmegaProcesses.lean), [one at $s=\omega$ and $\aleph_0$ at $s=\omega+1$](VCSimpler/FO/InternalProcessCount.lean). |
| How many occur at each $\omega<\xi<\omega_1$? | [Exactly $\aleph_0$ for each rank convention](VCSimpler/FO/OrbitCounts.lean), counting processes across all carriers. |
| How many have countable rank? | [Exactly $\aleph_1$](VCSimpler/FO/GraphProcesses.lean). Only countably many lie below any fixed countable bound. |
| What distinguishes processes at $s=\omega_1$? | [The number of centers outside the named sorts](VCSimpler/FO/UncountableAgreement.lean), counting all infinite sizes alike. This gives an upper bound of $\aleph_0$. |
| Does passing from the auxiliary structure to the graph change high ranks? | [Both ranks are preserved from $\omega^2$ onward](VCSimpler/FO/ExactRank.lean). |
| How many models realize one process? | On every uncountable carrier of size $\kappa$ where it occurs, [exactly $2^\kappa$ up to isomorphism, even requiring rigidity](VCSimpler/FO/RigidSpectrum.lean). |

[Every infinite carrier](VCSimpler/FO/FaceCarrier.lean) realizes all the
countable-rank processes. At **every realized rank** the multiplicity is
[exactly $\aleph_0$](VCSimpler/FO/FaceMultiplicity.lean), even on the
particular carrier where it occurs, with the unique exception of internal
rank $\omega$. This determines multiplicity without deciding which
uncountable ranks occur.

### Deletion height

A **path model** has cofinal thresholds and an infinite path of marked
nodes. Follow the hyperedges carried forever along this path and
identify two when their images coincide. These **survivors** form a
[system of finite blocks](VCSimpler/FO/AuxiliarySystem.lean). The
[deletion height](VCSimpler/FO/UnsignedSystems.lean) counts the rounds
before the deletion process stops. It is a separate invariant from either
tuple rank. Among countable path models with infinite systems there are
[exactly $\aleph_0$ processes at each countable height](VCSimpler/FO/HeightProcesses.lean),
even after fixing the number of centers outside the named sorts.

For path models with infinitely many survivors, on carriers of any size,
[four invariants classify the processes](VCSimpler/FO/WideClassification.lean).
They are the height $\alpha$, the number of centers outside the named
sorts, the supremum $K$ of the terminal grades, and whether a remaining
point has limiting entry strictly below $K$. Call such an entry **low**.
Count all infinite numbers of unused centers alike.

We can [vary the unused count](VCSimpler/FO/FaceGraph.lean)
on the same carrier while preserving the entire survivor system.
For an infinite system this keeps both ranks fixed. Thus every such
model witnesses exactly $\aleph_0$ processes on its carrier with its
pair of ranks, and exactly $\aleph_0$ at its deletion height.

Put $\rho=\omega+1+\alpha$, using ordinal addition in this order. The
[exact rank formulas](VCSimpler/FO/WideRankFormula.lean) are

| Terminal data | $r$ | $s$ |
| --- | --- | --- |
| $K=0$ and $\alpha$ a nonzero limit | $\rho$ | $\rho$ |
| No low entry, all other cases | $\rho$ | $\rho+1$ |
| A low entry | $\rho+1$ | $\rho+2$ |

The proof compares [level-one representatives](VCSimpler/FO/WideRank.lean)
that depart in the same round at different times. Level $n$ in the paper
has Lean index $n-1$. Conversely, for $\beta\le\alpha$, a graph
comparison through depth $\omega+1+\beta$ [recovers the labels](VCSimpler/FO/ReadStage.lean)
before round $\beta$. One more move reads the row at that round.
If deletion exhausts the system at a limit, the finitely many points
needed for any one tuple [disappear earlier](VCSimpler/FO/ReadBound.lean).

For the [upper bound](VCSimpler/FO/ReadBound.lean), a finite match that
respects the final data extends to every back-and-forth depth. The
[order correspondence](VCSimpler/FO/WideOrder.lean) grows with the match.
The two dense orders can even have different cardinalities.

### Bounds on uncountable ranks

Write $\mathfrak c=2^{\aleph_0}$. On a carrier of size $\kappa$,
[Lean proves](VCSimpler/FO/SurvivorBound.lean) that the survivor system has
size at most $\min(\kappa,\mathfrak c)$ and a unique stopping ordinal
$\alpha$ with $\lvert\alpha\rvert\le\min(\kappa,\mathfrak c)$.
Color each pair of survivors by a level at which both edges are light
together. A monochromatic set of color $n$ has at most $n$ elements.
The Erdős–Rado theorem bounds the number of survivors by the continuum.
Every continuing round removes a different point.

[At most $\aleph_0$ processes](VCSimpler/FO/WideMultiplicity.lean)
occur at any fixed ordinal rank, for either convention. Indeed, the
rank formulas allow only finitely many heights at a given rank.
At each height the four invariants have only countably many values.
[All the exceptional processes](VCSimpler/FO/WideCountExceptional.lean),
including those with finite survivor systems, have countable representatives
and together form a countable set.

[Both ranks](VCSimpler/FO/WideMultiplicityBounds.lean) are strictly below
the initial ordinal of $\min(\kappa,\mathfrak c)^+$. Thus the
[number of processes](VCSimpler/FO/WideCount.lean) is at most
$\min(\kappa,\mathfrak c)^+$ on carriers of size $\kappa$, and at most
$\mathfrak c^+$ across all carriers.

### Finite blocks for the lower bound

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

### Representing the family on the marked path

For at most $\mathfrak c$ generators, assign a different infinite binary
sequence to each generator. A **transversal** chooses one generator for
each occupied prefix of a fixed length. Every finite set of generators
[extends to a transversal](VCSimpler/FO/FaceTransversal.lean) once the
prefixes are long enough to distinguish its members.

Suppose a coherent family has strictly increasing face sizes $m_i$
depending only on the number $i$ of generators, with $m_0=0$ and
$m_1=1$. For a face with at least two generators, assume each proper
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

For a [one-vertex extension](VCSimpler/FO/FaceWeightFull.lean), assume
the provisional placements and the hypotheses on the old structure,
births, tags and sources of rows and maps. Choosing weights separately
for the new pairs preserves the old and requested diagrams and gives
all the unmarked finite laws, without a common bound on old weights.

## Lower bounds still to formalize

We still need to assemble the finite completions into one coherent
family for every allowed uncountable height, interpret the levels in
the auxiliary language and carry out all extension requests while
preserving the survivor system.
To attain the upper bound at every infinite size $\kappa$, it suffices
to realize each allowed uncountable height on a carrier of size at most
$\kappa$. [Changing the carrier](VCSimpler/FO/FaceCarrier.lean) then
gives a realization on the prescribed set. Exhaustion at any uncountable
initial ordinal $\theta$ with $|\theta|\le\mathfrak c$ would give both
ranks equal to $\theta$. In particular an exhausted realization at
$\omega_1$ would give exactly $\aleph_0$ processes of internal rank
$\omega_1$, where the infinitary sentence has just one.
