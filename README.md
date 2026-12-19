# A Lean formalization of *A short counterexample to the first-order Vaught conjecture*

by Nathanael L. Ackerman, Cameron E. Freer, and Robin W. Knight

**[Paper on Hexagon](https://hexagonmath.org/2612.02175v1)** · **[Index of the paper’s results in Lean](scripts/FirstOrderGuide.lean)** · **[Scott processes and ranks](ScottProcesses.md)**

The [main theorem](VCSimpler/FO/DecidableFirstOrderCounterexample.lean) gives a small
decidable complete first-order theory of simple graphs with exactly $\aleph_1$ many
countable models up to isomorphism and no nonempty perfect family of pairwise
nonisomorphic countable models. It has a computable $\forall\exists$ axiomatization.
Every homomorphism between models is an elementary embedding.

[`VCSimpler.finite_profile_spectrum`](VCSimpler/Spectrum.lean) proves that a
particular sentence of $L_{\omega_1,\omega}$ has the same number of countable
models up to isomorphism and no such perfect family. This shorter infinitary
counterexample builds on the
[Ackerman–Freer–Knight (AFK) paper on Hexagon](https://hexagonmath.org/2610.00188v1)
and the [vaught-conjecture-counterexample Lean repository](https://github.com/cameronfreer/vaught-conjecture-counterexample).
The countable models of this sentence are [classified by directed forests](VCSimpler/ForestIso.lean).

The first-order counterexample uses this infinitary counterexample and also
builds on ideas from the transfer argument in the
[Hexagon paper](https://hexagonmath.org/2612.01919v1) by Gabe Conant, James Freitag,
Matthew Harrison-Trainor, and Caroline Terry, as well as from
[Matthew Harrison-Trainor’s Lean repository](https://github.com/MatthewHT/Vaughts-conjecture).

[Comparator](comparator/README.md) checked both theorems against independent
statements using Lean, Nanoda, con-leche, and con-ron.

## Lean

The index follows the paper’s numbering. Run it to print the Lean statements,
or use Go to Definition in a Lean editor to open the proofs.

```sh
lake build
lake env lean scripts/FirstOrderGuide.lean
lake env lean scripts/ScottGuide.lean
lake env lean scripts/ProofSize.lean
lake env lean scripts/FirstOrderAudit.lean
```

Import `VCSimpler.Spectrum` for the infinitary theorem or `VCSimpler` for
the full library. The audits check axiom dependencies.
