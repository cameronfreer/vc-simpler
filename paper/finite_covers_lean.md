# Finite covers in Lean

[Finite covers and first-order spectra](finite_covers_first_order_v1.tex)
has two main theorems. The transfer (1.1) and direct construction (2.1)
remain hand proofs. Import `VCSimpler.FO` for the following lemmas.

| Paper | Formalized results |
| --- | --- |
| 1.4–1.10 | [Token counts](../VCSimpler/FO/Tokens.lean), [similarity inequalities](../VCSimpler/FO/Similarity.lean) and [stabilization along a path](../VCSimpler/FO/Path.lean) |
| 1.11 | [Termination of finite completion](../VCSimpler/FO/Completion.lean) |
| 2.6–2.9 | [Products and attachments](../VCSimpler/FO/Amalgam.lean), [preservation at every projection](../VCSimpler/FO/Intrinsic.lean) and [amalgamation under the strict budget](../VCSimpler/FO/Budget.lean) |
| 2.10 | [Reception in every infinite system of admitted base blocks](../VCSimpler/FO/System.lean) |
| 2.11–2.15 | [Finite observation](../VCSimpler/FO/Observation.lean), [projected matches and recovery](../VCSimpler/FO/Matches.lean) and [fitting extensions](../VCSimpler/FO/Fitting.lean) |
| 2.16 | [Compact matching](../VCSimpler/FO/Compact.lean) |

The first-order axioms, path classification, Borel correspondence,
higher receiving levels and terminal count remain on paper.
Run `lake env lean scripts/FirstOrderAudit.lean` after `lake build` to
check the [audited declarations](../scripts/FirstOrderAudit.lean).
