# Independent spectrum check

[Comparator](check.sh) checks the [solution](Solution.lean) against
[Palomar’s statement](https://github.com/cameronfreer/vaught-conjecture-palomar/blob/032ccb7/Palomar/Challenge.lean).
The [local reference](Challenge.lean) contains the goal with a `sorry`.
The solution imports only [`VCSimpler.Spectrum`](../VCSimpler/Spectrum.lean).

Run from the repository root on Linux with the pinned Lean toolchain,
Bash, jq, GNU coreutils and bubblewrap with user namespaces enabled.

```sh
bash comparator/check.sh
```

The script verifies the reference checksum, exports the two modules
separately and checks the proof with Lean’s kernel and Nanoda. It also
tests rejection of an admitted proof, a weaker statement and a change
to the finite-model condition. Use `--paranoid` for additional kernels.

Run on a trusted checkout. Lake builds the project outside the export
sandboxes. Logs are in `.lake/comparator/run.*/`.
