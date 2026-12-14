# Finite covers and first-order spectra

The [paper](finite_covers_first_order_v1.tex) treats the transfer and the direct first-order construction. It is separate from the infinitary v172 paper. Import `VCSimpler.FO` for the Lean development.

**Verification is partial.** The two main theorems, 1.1 and 2.1, are hand proofs. The principal complete Lean argument in this development is the intrinsic finite completion of Section 2. It starts with actual profile charts and the recursive strict budget, and ends with a single admitted extension that works at all projections. There is also a proof of reception in every infinite system of the admitted base blocks.

## Where to start

* [Budget.lean](../VCSimpler/FO/Budget.lean) defines `Intrinsic.Admitted` by recursion on size. The cost test splits into the size inequality in `Offer.small` and the bound on entries in `Affordable`. The root is listed first. A request with no new points holds by the given copy of the root. The equality of the recursive test with the finite lists used by the construction is `admission_iff`.
* [Intrinsic.lean](../VCSimpler/FO/Intrinsic.lean) uses the size of a trigger, the requested indexed extension and the addresses of its root as the key of a missing request. Several triggers can use the same key. The proof of `Lists.finish` applies the descending induction to actual chart extensions. The relation `Keeps` records all the data preserved by the same inclusion at every cut.
* [System.lean](../VCSimpler/FO/System.lean) defines actual blocks by their enumerations in an infinite set. The proof of `Intrinsic.System.receives` finds two nested covers of the given root and applies the intrinsic test inside the larger one.

## Coverage

All names in the table are relative to `VCSimpler.FO`, except for the shared profile results.

| Paper | Checked statements and hypotheses |
| --- | --- |
| 1.4 | `Tokens.canonical` and `Tokens.unique` give positive multiplicities and uniqueness. `supported_iff` gives closure when absence sets represent all parts. |
| 1.6, 1.10 | `Similarity.cross_iff`, `triangle`, `parent` and `clone` check the similarity calculations in the two constructions. |
| 1.8 | `stabilize` proves eventual full domains and constant sizes from the weight gap, monotonicity, cofinality and the low image cardinality condition. |
| 1.11 | `Requests.complete` proves termination. `Admission.finish` uses a single attachment operation with persistence and a bound on new parts. |
| 2.2–2.6 | Shared profile, restriction and schedule lemmas, `RootLabel.extend_all` and `through_all_cuts`. The argument for arbitrary parts uses the shared profile calculus with the splitting requirement switched off. |
| 2.7 | `product` proves the arbitrary finite product with optional left protection and projected grade control. `placement` constructs the span when the root is listed first. |
| 2.8–2.9 | `attach`, `forget_exact`, `serve`, `Intrinsic.Offer.lift`, `Intrinsic.extend`, `Intrinsic.Lists.finish`, `Intrinsic.bounded_finite`, `Intrinsic.hereditary`, `Intrinsic.admission_iff`, `Intrinsic.finish` and `Intrinsic.amalgamate`. The amalgamation statement handles the case in which both inputs are proper in the union. If one side is the root, take the other side. |
| 2.10 | Empty and singleton admission, `automatic` and `Intrinsic.System.receives` prove the base reception assertion. |
| 2.11 | `one_move` proves the finite replacement with unchanged projection and prescribed root labels. |
| 2.12–2.13 | `Covers.legal_b` and `Covers.resolved` work on a directed family of covers. `recover` proves the low forces minimality and recovers the donor from any lift of the projected copy fixing the specified side. |
| 2.14–2.15 | `fit` and `Intrinsic.fit_admitted` give the fitting construction before and after completion. `Covers.determines` gives the bounded-grade determining-cover argument. |
| 2.16 | `stabilize_matches` and `compact_match` give a bijection and a common witness to all finite agreements under the decreasing-match, extension and closedness hypotheses. |

The first-order language, axiom schemes, full configuration amalgamation, path realization and lifting, exceptional models, smallness, decidability and Borel maps remain on paper. So do normalization and the label quotient for the general transfer. The infinite receiver construction at higher stages, terminal classification, and the application of compact matching to the first-order presentations also remain on paper. The existing v172 spectrum theorem concerns a different class of charts.

## Reproduce the checks

From the repository root run

```sh
lake build
lake env lean scripts/FirstOrderAudit.lean
lake env lean scripts/ProofSize.lean
mkdir -p .lake/tex
latexmk -pdf -halt-on-error -outdir=.lake/tex paper/finite_covers_first_order_v1.tex
```

The [first-order audit](../scripts/FirstOrderAudit.lean) checks 36 declarations for dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. It also checks that the binary default remains in force after importing the entire development and that an arbitrary-parts span with both sides adding several points is available. `ProofSize.lean` measures the existing infinitary targets. Its spectrum number does not measure a first-order proof.
