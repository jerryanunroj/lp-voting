# Guide to the formalization

This guide is for readers who want to check the Lean project against the [paper](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7893838). The [README](README.md) has the table of the 17 numbered results.

- [Claims without a number](#claims-without-a-number)
- [Reading the statements](#reading-the-statements)
- [Where a Lean proof differs from the paper](#where-a-lean-proof-differs-from-the-paper)
- [How the limiting election is built, and why](#how-the-limiting-election-is-built-and-why)
- [Verification](#verification)

## Claims without a number

These are also in the namespace `Voting.Paper` in [Voting.lean](Voting.lean).

| Section | Claim | Name |
|---|---|---|
| 1 | $2<D_p<D_{\rm Met}$ | `between_benchmarks` |
| 1, 6 | One rule for all exponents in $[\alpha,\beta]$ | `exponent_interval` |
| 1 | Deterministic rules: no guarantee below three | `deterministic_example` |
| 2.1 | Optima as infima over ordinal rules | `rules` |
| 2.1 | Every profile has a realization in $\ell_p$ | `realization` |
| 2.1, A.2 | Distinct locations and strict comparisons | `ties` |
| 2.2 | The Condorcet cycle, including $p=1$ | `condorcet_cycle` |
| 2.3 | The two-candidate optimum $L_n$ | `two_candidate_benchmark` |
| 2.3 | $L_n$ as a lower bound in every dimension | `line_bound` |
| 2.3 | Equation (squares) | `squares_rule` |
| 2.3 | Equation (support) | `support_bounds` |
| 2.3 | Equation (budget) | `first_place_test` |
| 2.3 | Random favorite, $3-2/n$ | `random_favorite` |
| 2.3 | Only two candidates with first-place votes | `two_favorites` |
| 3.1 | Deleting a candidate from a lottery | `lottery_deletion` |
| 3.1 | Monotonicity and limits in the number of candidates | `candidate_limits` |
| 3.2 | Equation (binary) | `tests` |
| 3.2 | Seven voters force $2+1/83$ | `seven_voters` |
| 3.2 | Transfer fails at $D=2$ | `why_a_margin` |
| 3.3 | Survivors of a round | `survivors` |
| 3.3 | Thresholds and twelve rounds | `thresholds` |
| 3.3 | Committees for the cycle | `committee_objections` |
| 3.5 | Equation (path) | `path_bounds` |
| 4.1 | Certificate for the three ballots | `cycle_certificate` |
| 4.1 | Price inequalities and their converse | `price_test` |
| 4.1 | Prices equal to one | `unit_prices` |
| 4.2 | Uniqueness of midpoints | `midpoints` |
| 5.1, C | The limiting election of balanced profiles | `limiting_election` |
| 5.1, C | The limiting election with infinite radii | `limiting_rays` |
| 5.3 | At most $1/q$ farthest locations | `farthest_locations` |
| 6 | The constant vanishes at both ends | `constant_vanishes` |
| 6 | The planar example with 51 voters | `planar_example` |
| 6 | The largest-coordinate distance | `largest_coordinate` |
| 7 | Table of optima, reading of Theorem 4 | `size_table` |
| 7.2 | Equation (roottest), exact value $2+1/83$ | `exact_optimum` |
| 8 | A finite dimension suffices | `dimension_suffices` |
| E.1 | Large exponents | `large_exponents` |
| E.2 | Three candidates in $\ell_1^3$ | `city_block_realization` |
| F.1 | Three to six voters, $2+1/51$ | `small_electorates` |
| F.2 | The metric lower bound $2+1/83$ | `metric_lower_bound` |

## Reading the statements

- **Letters.** The exponent $p$ of the paper is `s`, and `p` is a profile. The number $\lambda$ is `L`, so $D=1+2\lambda$ is `1 + 2 * L`.
- **Elections.** [Model](Voting/Model.lean) uses finite, nonempty types of voters and candidates. A `Profile` gives each voter injective natural-number ranks. [Orders](Voting/Orders.lean) proves that these represent all linear orders and that only comparisons matter. A `Scene p X` is a realization of `p` in the metric space `X`, with distance ties and coincident locations allowed. `Scene.strict` excludes both. `x.cost c` is the mean distance from the voters to `c`.
- **Guarantees.** `General D p P` says that the lottery `P` costs at most `D` times any candidate in every realization in every metric space. `InLp s D p P` says this for `Space s d`, which is $\mathbb R^d$ with the $\ell_s$ norm, for every dimension `d` at once. [LpSpace](Voting/LpSpace.lean) defines the space through Mathlib's `PiLp`. An exponent below one is read as one, so that the optima are defined for every real number. All statements assume `1 ≤ s` or `1 < s`.
- **Optima.** `DMet` and `DLp s` are the infima of the numbers `D` such that every profile has a lottery guaranteeing `D`. `DMetM m`, `DLpM s m`, `DMetNM n m` and `DLpNM s n m` fix the number of candidates, or of voters and candidates. `bySize s d n m` and `strictSize s d n m` also fix the dimension. [Rules](Voting/Rules.lean) and [RuleSizes](Voting/RuleSizes.lean) prove that these are the infima over ordinal voting rules.
- **Uniform constants.** In Theorems 1, 2 and 4, Lemma 2 and Proposition 1 the constant comes before the voters, the candidates, the profile and, where the paper says so, the guarantee.
- **Sequences.** `Election.Tight e a L` is equation (tight) for a sequence `e` of elections with comparators `a`. Sets and dimensions may vary along the sequence. `Apart` says that the relative distance from the comparator is bounded away from zero.
- **The limiting election.** [Limit](Voting/Limit.lean) lists the properties in Section 5.1, and Lemmas 6 to 8 are proved for every object with these properties. `limiting_election` and `limiting_rays` prove that every tight sequence has one, and that distances, vote shares and ballots pass to it.
- **Measurability.** In Lemma 7(b) the cone $N$ is a measurable set of locations. As in Appendix C of the paper, in the constructed limiting election these are the sets in the $\sigma$-algebra generated by the distances to points. The Lean statement also assumes that $-N$ is measurable. For this $\sigma$-algebra that follows from the measurability of $N$, since $x\mapsto-x$ preserves distances. Lemma 8 gives a measurable event of loyal voters.

## Where a Lean proof differs from the paper

- *An interval of exponents.* Theorem 2 and Propositions 1 to 3 are proved for all exponents in $[\alpha,\beta]$ with $1<\alpha$ at once. The paper's statements are the case $\alpha=\beta$, and the interval gives the last claim of Section 6.
- *Theorem 4.* The paper takes the metric lower bound $2+1/83$ from Appendix F.2, which is `metric_lower_bound` here. The Lean proof uses the weaker bound $2+1/416$ from `compromise_family`, which an earlier version of Section 7.3 derived.
- *Limiting election.* It is an ultraproduct of the spaces with a Loeb measure ([Ultra](Voting/Ultra.lean), [Loeb](Voting/Loeb.lean), [Construct](Voting/Construct.lean), [ConstructLimit](Voting/ConstructLimit.lean)). The reasons are given [below](#how-the-limiting-election-is-built-and-why).
- *Proposition 3.* The proof uses compactness of the set of distance tables, equation (radial) in integrated form, and one location per ballot.
- *Lemma 1 for $p<q<2$.* The stable variables are replaced by sums of symmetric Pareto variables that converge to them ([StableTools](Voting/StableTools.lean), [Stable](Voting/Stable.lean)).
- *Unused hypotheses.* The proof of Proposition 2(a) does not use $D\le3$, and in Proposition 1 the condition $\delta\le1$ follows from $2+\delta\le D\le3$. The statements keep the hypotheses of the paper.

No gap or error in the paper's proofs was found. Two small steps in Appendices A.1 and B.1 are left to the reader in the paper and are written out in Lean.

- Appendix A.1 uses that the mean of random vectors in a closed convex cone lies in the cone.
- In Appendix B.1 the voters not yet covered may run out before the last round, and the union of the committees has to be nonempty.

## How the limiting election is built, and why

Two constructions were compared on Proposition 2(a).

1. An ultraproduct of the spaces with a Loeb measure. The counts are then exact, as in the paper.
2. Finite probabilities along the sequence, with events defined by tolerances that shrink. The core of (a) was proved this way too (205 lines, not part of this project), without the final link to sequences of elections.

Both work for (a). We chose the first for all parts. In (b) and (c) the second needs a chain of tolerances through every lemma, a separate lemma that finds thresholds with little mass near them, and clusters of candidate sequences in place of finitely many locations. Lemma 7(b), which is stated for an arbitrary cone, has no direct finite version. This part of the comparison is an analysis on paper, not a proof in Lean. With the first construction the difficulty is confined to the modules `Ultra`, `Loeb`, `Measurability` and `Construct`.

## Verification

[lean-toolchain](lean-toolchain) selects Lean 4.37.0-rc1. [lakefile.toml](lakefile.toml) pins Mathlib to `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`. [lake-manifest.json](lake-manifest.json) fixes its dependencies. Omit `.lake/` when sharing the sources. To compare the files with the verified copy, run `shasum -a 256 -c SHA256SUMS`.

- `./replay.sh` builds the library, runs the axiom audit and rechecks the project with `leanchecker --fresh`.
- `./replay.sh --external` also exports the proof terms with their dependencies. It checks the export with `leanchecker-paranoid`, Lean4Lean and Nanoda, which the pinned toolchain provides. [nanoda.json](nanoda.json) asks Nanoda to print the statements in `Voting.lean`.
- [Audit.lean](Audit.lean) requires that every module in `Voting/` is loaded. It examines every declaration of the project, including private lemmas, rejects local axioms, and allows only `propext`, `Classical.choice` and `Quot.sound`.
- [ProofMap.lean](ProofMap.lean) checks which results occur in the dependencies of each numbered result and writes the full lists to `.lake/replay/deps/`.
