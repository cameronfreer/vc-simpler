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

### Deletion height

In a path model, follow the hyperedges carried forever by the marked path,
identifying two when their images coincide. These **survivors** form a
[system of finite blocks](VCSimpler/FO/AuxiliarySystem.lean). The
[deletion height](VCSimpler/FO/UnsignedSystems.lean) counts the rounds
before the deletion process stops. It is a separate invariant from either
tuple rank. Among countable path models with infinite systems there are
[exactly $\aleph_0$ processes at each countable height](VCSimpler/FO/HeightProcesses.lean),
even after fixing the number of centers outside the named sorts.

For countable path models with infinitely many survivors,
[four invariants classify the graphs](VCSimpler/FO/EqualTerminalGraphCountable.lean).
They are the height $\alpha$, the number of centers outside the named
sorts, the supremum $K$ of the terminal grades, and whether a remaining
point has limiting entry strictly below $K$. Call such an entry **low**.
Count all infinite numbers of unused centers alike.

Put $\rho=\omega+1+\alpha$, using ordinal addition in this order. The
[exact rank formulas](VCSimpler/FO/CountableRankFormula.lean) are

| Terminal data | $r$ | $s$ |
| --- | --- | --- |
| $K=0$ and $\alpha$ a nonzero limit | $\rho$ | $\rho$ |
| No low entry, all other cases | $\rho$ | $\rho+1$ |
| A low entry | $\rho+1$ | $\rho+2$ |

The proof compares [level-one representatives](VCSimpler/FO/SurvivorRank.lean)
that depart in the same round at different times. Conversely, a graph
comparison through depth $\omega+1+\beta$ [recovers the labels](VCSimpler/FO/ReadStage.lean)
before round $\beta$. One more move reads the row at that round.
If deletion exhausts the system at a limit, the finitely many points
needed for any one tuple [disappear earlier](VCSimpler/FO/ReadBound.lean).

The [lower bound](VCSimpler/FO/WideRank.lean) $r\ge\omega+1+\alpha$ holds
at every positive height on arbitrary carriers. A low entry makes the
inequality strict, and a positive terminal grade forces $s>\omega+1+\alpha$
at positive height.

Write $\mathfrak c=2^{\aleph_0}$. On a carrier of size $\kappa$,
[Lean proves](VCSimpler/FO/SurvivorBound.lean) that the survivor system has
size at most $\min(\kappa,\mathfrak c)$ and a unique stopping ordinal
$\alpha$ with $\lvert\alpha\rvert\le\min(\kappa,\mathfrak c)$.
Color each pair of survivors by a level at which both edges are light
together. A monochromatic set of color $n$ has at most $n$ elements.
The Erdős–Rado theorem bounds the number of survivors by the continuum.
Every continuing round removes a different point.

## Further graph calculations under review

The following are **hand-proof claims**. The Lean results above cover
only parts of these calculations.

* At each rank $\omega_1\le\xi<\omega_2$ there are exactly $\aleph_0$
  graph processes for either convention. In particular the two constructions
  give different answers at internal rank $\omega_1$.
* Every ordinal satisfying the deletion height bound occurs. For an
  uncountable initial ordinal $\theta$, the proposed count for each
  rank convention is $\aleph_0$ if $\lvert\theta\rvert\le\mathfrak c$
  and zero otherwise. In particular height $\omega_2$ and rank
  $\omega_2$ would each occur precisely when the continuum hypothesis fails.
* For each infinite $\kappa$, the proposed number of processes realized
  on a carrier of size $\kappa$ is $\min(\kappa,\mathfrak c)^+$.
  This gives $\aleph_2$ on a carrier of size $\aleph_1$ and
  $\mathfrak c^+$ across all carriers.

The proposed construction assigns distinct binary sequences to the
generators. At each level a finite prefix separates some of them.
A compatible representation of the blocks on every choice of one
generator per prefix lets each finite set of generators appear at a
sufficiently late level.

The last count uses deletion heights directly. A realization at each
height gives the lower bound. For the upper bound, at a fixed height
one can record a terminal grade and, for finite grade, a finite labelled
block attaining that grade. The labels use only earlier rounds. Comparing
two such records after making the two models countable by forcing
reduces the comparison to the countable classification.
