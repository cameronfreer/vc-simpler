# Finite profiles and Vaught’s conjecture

[Finite profiles and the infinitary Vaught spectrum](paper/finite_profiles_spectrum_v172.tex)
constructs a sentence of $L_{\omega_1,\omega}$ with exactly $\aleph_1$
countable models up to isomorphism and no perfect set of pairwise
nonisomorphic models. The Lean proof is
[`VCSimpler.finite_profile_spectrum`](VCSimpler/Spectrum.lean).

[Finite covers and first-order spectra](paper/finite_covers_first_order_v1.tex)
gives a transfer theorem and a direct first-order construction.
The [Lean guide](paper/finite_covers_lean.md) identifies which lemmas
are formalized. Both first-order theorems remain hand proofs.

## Lean

```sh
lake build
lake env lean scripts/ProofSize.lean
lake env lean scripts/FirstOrderAudit.lean
```

Import `VCSimpler.Spectrum` for the infinitary theorem or `VCSimpler` for
the full library. The audits check axiom dependencies. [Comparator](comparator/README.md)
checks the spectrum proof against an independent statement.
