# A Lean formalization of *A short counterexample to the first-order Vaught conjecture*

by Nathanael Ackerman, Cameron Freer, and Robin Knight

The shorter infinitary counterexample builds on the
[Ackerman–Freer–Knight (AFK) paper on Hexagon](https://hexagonmath.org/2610.00188v1)
and the [vaught-conjecture-counterexample Lean repository](https://github.com/cameronfreer/vaught-conjecture-counterexample).

The first-order counterexample uses this infinitary counterexample and also
builds on ideas from the transfer argument in the
[Hexagon paper](https://hexagonmath.org/2612.01919v1) by Gabe Conant, James Freitag,
Matthew Harrison-Trainor, and Caroline Terry, as well as from
[Matthew Harrison-Trainor’s Lean repository](https://github.com/MatthewHT/Vaughts-conjecture).

[`VCSimpler.finite_profile_spectrum`](VCSimpler/Spectrum.lean) proves
that a particular sentence of $L_{\omega_1,\omega}$ has exactly $\aleph_1$ many countable
models up to isomorphism and no perfect family of pairwise
nonisomorphic countable models.

[The first-order theorem](VCSimpler/FO/DecidableFirstOrderCounterexample.lean)
gives a small decidable complete theory of simple graphs with the same spectrum
and a computable $\forall\exists$ axiomatization. Every homomorphism between
models is an elementary embedding.

[Comparator](comparator/README.md) checked both theorems against independent
statements using Lean, Nanoda, con-leche, and con-ron.

## Lean

```sh
lake build
lake env lean scripts/ProofSize.lean
lake env lean scripts/FirstOrderAudit.lean
```

Import `VCSimpler.Spectrum` for the infinitary theorem or `VCSimpler` for
the full library. The audits check axiom dependencies.
