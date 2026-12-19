# A counterexample to partial transfer after a two-test Hochberg procedure

**ainergiz · v1.1.0**  
Mathematical example and Lean proof prepared with AI assistance. No peer review.

## The rule

At family level α, with 0 < α < 1, let the ordered primary p-values be p(1) ≤ p(2).

1. If p(2) ≤ α, reject both primary hypotheses and test a secondary hypothesis at α.
2. Otherwise, if p(1) ≤ α/2, reject only the primary hypothesis with the smaller p-value and test the secondary hypothesis at α/2.
3. Otherwise, reject neither and stop.

## A partial-null configuration

Let one primary null and the secondary null be true. Give them independent uniform p-values U and V on [0, 1]. Let the other primary null be false with a p-value fixed strictly between 0 and α/2.

There are two disjoint ways to make a first false rejection.

- If U ≤ α, both primaries are rejected. This has probability α.
- If U > α, only the false primary null is rejected. The secondary is then falsely rejected if V ≤ α/2. This adds probability (1 − α)α/2.

The family-wise error probability is therefore **α + (1 − α)α/2**, strictly greater than α.

At α = 0.05 this gives **0.05 + 0.95 × 0.025 = 0.07375**, or **7.375%**.

An exact finite check gives the same result. Draw U and V independently and uniformly from {1/40, 2/40, …, 1}. These are valid null p-values because their cumulative probabilities never exceed the cutoff. Of 1,600 equally likely pairs, 80 give a primary error and 38 more give a secondary error. Thus 118/1,600 = 59/800.

This disproves strong family-wise error control for the combined rule under the stated assumptions. The two-primary Hochberg step on its own has error probability α in this configuration.

## Machine-checked proof

`HochbergCarry.lean` proves the rule's error event and its probability for continuous uniform p-values in Lean 4 with Mathlib. The finite check on the grid of 40 values above is separate arithmetic and is not in the file. In the file, `p1` is the p-value of the true primary null (U above), `p2` that of the false primary null, and `p3` that of the secondary null (V above).

| Theorem | What it says |
|---|---|
| `fwe_iff` | If `p2 ≤ α/2`, the rule makes a false rejection exactly when `p1 ≤ α` or `p3 ≤ α/2`. |
| `volume_fwe` | For 0 ≤ α ≤ 1, that region of the unit square has area α + (1 − α)α/2. This is its probability when `p1` and `p3` are independent and uniform. |
| `volume_fwe_twentieth`, `inflation_twentieth` | At α = 1/20 the area is 59/800, and 1/20 < 59/800. |
| `inflation` | α < α + (1 − α)α/2 for every 0 < α < 1. |
| `prob_fwe_gt_iff` | No independence assumed: under any joint distribution, the probability of a false rejection exceeds P(p1 ≤ α) exactly when P(p1 > α and p3 ≤ α/2) > 0. |
| `measure_fwe_le` | Under any joint distribution, the probability of a false rejection is at most P(p1 ≤ α) + P(p3 ≤ α/2). |
| `fwe_iff_R1`, `volume_fwe_R1` | First change to the rule: test the secondary hypothesis only when both primaries are rejected. In the same configuration the probability is α. |
| `fwe_iff_R2`, `volume_fwe_R2`, `bound_R2` | Second change: replace the step-up test by a Bonferroni split, each rejection passing α/2 to the secondary. In the same configuration the probability is α − α²/4 ≤ α. |

For uniform p-values the bound in `measure_fwe_le` is α + α/2 = 3α/2; that substitution is not part of the file. The two changed rules are evaluated in this configuration only; the file does not prove that they control the error rate in every configuration.

The file contains no `sorry`. It ends with `#print axioms` for every theorem, and each depends only on `propext`, `Classical.choice` and `Quot.sound`.

To check it, with [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

`lean-toolchain` pins Lean 4.36.0 and `lake-manifest.json` pins the Mathlib revision.

## Prior work

The underlying fact is known. Dmitrienko, Tamhane and Wiens showed that carrying the type I error rate of rejected hypotheses forward to the next family requires a separable procedure in the earlier family, that the Bonferroni procedure is separable while the Holm, Hochberg, fallback and Dunnett procedures are not, and that truncated versions of these procedures are separable. The example here is one explicit instance of that result for two primary hypotheses, with the exact size of the excess.

Dmitrienko A, Tamhane AC, Wiens BL. General multistage gatekeeping procedures. *Biometrical Journal* 2008;50(5):667–677. [doi:10.1002/bimj.200710464](https://doi.org/10.1002/bimj.200710464)

## Fingerprint

SHA-256 of the original bytes of a separate private document

```text
3089791241b9d1bc420af2f4aac42c3d89325acb3a5f68d7f8178bf17601971a
```
