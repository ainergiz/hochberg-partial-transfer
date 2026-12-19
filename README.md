# A counterexample to partial transfer after a two-test Hochberg procedure

**ainergiz · v1.0.0**  
Mathematical example prepared with AI assistance. No peer review.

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

## Fingerprint

SHA-256 of the original bytes of a separate private document

```text
3089791241b9d1bc420af2f4aac42c3d89325acb3a5f68d7f8178bf17601971a
```
