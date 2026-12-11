# vc-simpler

Lean formalization of the finite-profile construction in draft v146. The witness
`VCSimpler.Coding.sentence` asks for the exact reception of minimal finite donors
in a countable relational language.

The main theorem `VCSimpler.finite_profile_spectrum` proves that the sentence has
exactly ℵ₁ countable models up to isomorphism and has no nonempty perfect family
of pairwise nonisomorphic countable models. Its corollary
`VCSimpler.not_vaughtConjecture` uses TauCeti's perfect-set formulation.
Both declarations are in [VCSimpler.lean](VCSimpler.lean).

The project constructs the finite amalgams, receiving levels, terminal types,
and Knight back-and-forth matches. TauCeti supplies infinitary syntax and
semantics, model spaces and counting, and the back-and-forth theorems connecting
these matches to isomorphism and thinness. The thinness step is in
[HeightSpectrum.lean](VCSimpler/HeightSpectrum.lean).

Build with `lake build`. The manifest pins TauCeti and mathlib for Lean 4.37.0-rc2.
