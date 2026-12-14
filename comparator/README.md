# Independent check of the spectrum theorem

Run from the repository root on Linux with the pinned Lean toolchain, Bash,
jq, GNU coreutils and bubblewrap. Bubblewrap needs permission to create user
namespaces. The first build needs the usual Lake dependencies.

```sh
bash comparator/check.sh
bash comparator/check.sh --paranoid
```

The first command replays the solution with Lean's default kernel and
Nanoda. The second also runs Lean's paranoid kernel, lean4lean, con-leche
and con-ron. Either command exits unsuccessfully if any requested kernel
fails or a negative test gives an unexpected result. Logs go under
`.lake/comparator/run.*/`. Large intermediate exports are removed on exit.

## What is being proved?

[Challenge.lean](Challenge.lean) is a byte-for-byte copy of
[Palomar's reference at 032ccb7](https://github.com/cameronfreer/vaught-conjecture-palomar/blob/032ccb7/Palomar/Challenge.lean).
It defines the syntax and semantics of infinitary logic using only Mathlib
imports. Its single `sorry` specifies the goal
`PalomarChallenge.independent_challenge`. The challenge is outside the
library and the solution's imports.

The goal asks for a countable relational language and one sentence of
$L_{\omega_1,\omega}$ with exactly $\aleph_1$ isomorphism classes on the
natural numbers, no finite models (including the empty structure), and no
nonempty perfect set of pairwise nonisomorphic models in the product of
Boolean coordinates.

[Solution.lean](Solution.lean) imports only
[`VCSimpler.Spectrum`](../VCSimpler/Spectrum.lean). It lifts the symbols
of the one-point sentence to the universe in the reference. A coordinate
homeomorphism identifies the two spaces of models, preserving satisfaction
and isomorphism. This transports the cardinality and perfect-set conclusions
of `finite_profile_spectrum`. The infinitude clause in `Coding.realize_sentence`
excludes every finite carrier.

## What is checked?

1. The script verifies [the reference checksum](Challenge.sha256) and
   builds `VCSimpler.Spectrum` with the repository manifest.
2. In separate bubblewrap environments it compiles and exports the target
   from each module. The reference search path has the toolchain, Mathlib
   and Mathlib's dependencies. Only the solution side adds TauCeti and
   the project library.
3. Lake Comparator compares the proposition and its definitions and
   checks the proof with the selected kernels. The allowlist is
   `propext`, `Quot.sound` and `Classical.choice`.

Three negative tests must be rejected for specific reasons. The reference
itself as a solution uses `sorryAx`. Replacing the theorem by `True`
changes the statement. Quantifying only over nonempty finite domains
changes `NoFiniteModels` while preserving the text of the target.

The script uses Lake's export replay options. It trusts the local toolchain,
build inputs and exporter for the connection between source and exported
declarations. Run it on a trusted checkout. The ordinary project build is
outside the export sandboxes. The check covers the spectrum theorem and
its dependencies. Use `lake env lean scripts/ProofSize.lean` after
`lake build` for the wider project axiom audit.
