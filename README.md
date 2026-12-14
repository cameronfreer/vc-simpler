# A short disproof of Vaught's Conjecture

by Nathanael Ackerman, Cameron Freer, and Robin Knight

The shorter infinitary counterexample builds on the
[Ackerman–Freer–Knight (AFK) paper on Hexagon](https://hexagonmath.org/2610.00188v1)
and the [vaught-conjecture-counterexample Lean repository](https://github.com/cameronfreer/vaught-conjecture-counterexample).

The first-order counterexample builds on ideas from the
[Hexagon paper](https://hexagonmath.org/2612.01919v1) by Gabe Conant, James Freitag,
Matthew Harrison-Trainor, and Caroline Terry, as well as from
[Matthew Harrison-Trainor’s Lean repository](https://github.com/MatthewHT/Vaughts-conjecture).

[`VCSimpler.finite_profile_spectrum`](VCSimpler/Spectrum.lean) proves
that a sentence of $L_{\omega_1,\omega}$ has exactly $\aleph_1$ countable
models up to isomorphism and no perfect family of pairwise
nonisomorphic countable models.

[Classification by directed forests](VCSimpler/PaperII.lean) and
[Scott process counts](VCSimpler/ProcessCount.lean).

[First-order construction lemmas](VCSimpler/FO.lean).

## Lean

```sh
lake build
lake env lean scripts/ProofSize.lean
lake env lean scripts/FirstOrderAudit.lean
```

Import `VCSimpler.Spectrum` for the infinitary theorem or `VCSimpler` for
the full library. The audits check axiom dependencies. [Comparator](comparator/README.md)
checks the spectrum proof against an independent statement.
