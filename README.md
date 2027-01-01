# The Value of Geometry in Ordinal Voting

**Jerry Anunrojwong** · Yale School of Management

**[Read the paper on SSRN](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7891878)**

[Lean statements of the 17 numbered results](Voting.lean) · [Guide to the formalization](GUIDE.md) · [Verification record](verification.txt)

## Abstract

A social planner wants to minimize the sum of voters' distances to the winner but observes only their rankings of the candidates. Voters and candidates are points in a space of unknown dimension, and distances are measured by the $\ell_p$ norm. In sufficiently high dimension, every collection of rankings is consistent with such distances. Can the planner still benefit from knowing the norm? We measure performance by distortion, the worst-case ratio of expected total distance to the minimum achievable by any candidate. For deterministic rules, the optimal distortion is known to be three with or without this knowledge. For randomized rules, we prove that for every $1<p<\infty$ the optimum is strictly lower than in general metric spaces. The improvement holds for every number of candidates greater than two and does not vanish as that number grows. The key insight is that midpoints are unique in these norms, which restricts how a voting rule can approach its worst-case distortion. We mix lotteries designed for general metric spaces, applied after successive rounds of elimination, with a lottery over a small committee that is sure to contain a nearly optimal candidate whenever the other lotteries are close to their worst case. Euclidean distance gives the smallest optimum among all these norms, and the improvement disappears as $p$ grows. We also characterize exactly which election sizes admit a strict improvement.

## The formalization

This Lean 4 project proves all four theorems, four propositions and nine lemmas of the paper for every $\ell_p$ norm with $1<p<\infty$, together with its examples and the claims of Appendices A–F. There is no `sorry` and no use of `native_decide`, and every proof depends only on Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. No solver output or numerical certificate enters from outside Lean.

Results that the paper quotes from the literature without using them in a proof are not formalized. These are the deterministic rule that guarantees three, the rule that guarantees two on a line for any number of candidates, and the published numerical bounds on $D_{\rm Met}$. The open questions are also outside.

## From the paper to Lean

The names below are in the namespace `Voting.Paper` in [Voting.lean](Voting.lean). Each statement is followed by a short proof that points into the library.

| Paper | Name | Where to follow the argument |
|---|---|---|
| Theorem 1, uniform separation | `theorem1` | [Seven voters](Voting/Example.lean), [one gap for all numbers of candidates](Voting/Separation.lean) |
| Lemma 1, embedding finite sets | `lemma1` | [Cone of distance powers, and $q=2$](Voting/Embed.lean), [Carathéodory for cones](Voting/ConeCaratheodory.lean), [$p\le q\le2$](Voting/Stable.lean) |
| Theorem 2, transfer | `theorem2` | [Transfer](Voting/Transfer.lean), [one mixture](Voting/Mixture.lean) |
| Lemma 2, small committees | `lemma2` | [Committee](Voting/Committee.lean) |
| Proposition 1, few candidates | `proposition1` | [Uniform improvement](Voting/Few.lean) |
| Proposition 2, near equality | `proposition2` | [Part (a)](Voting/ConstructFirst.lean), [parts (b) and (c)](Voting/Geometry.lean) |
| Lemma 3, moving a tight comparator | `lemma3` | [Moves](Voting/Move.lean), [rounds](Voting/Rounds.lean) |
| Lemma 4, metric certificate | `lemma4` | [Price test](Voting/PriceTest.lean), [choices](Voting/Choices.lean), [slack](Voting/Trial.lean), [conditional laws](Voting/Conditional.lean) |
| Lemma 5, support | `lemma5` | [Support](Voting/Support.lean) |
| Proposition 3, one profile | `proposition3` | [Hard realizations](Voting/OneProfileTables.lean), [two rays](Voting/OneProfileRays.lean), [induction](Voting/OneProfile.lean), [distributions over ballots](Voting/BallotDistribution.lean) |
| Lemma 6, choosing the axis | `lemma6` | [Axis](Voting/Axis.lean) |
| Lemma 7, voters around the axis | `lemma7` | [Axis](Voting/Axis.lean) |
| Lemma 8, loyal voters | `lemma8` | [Loyal voters](Voting/LoyalVoters.lean) |
| Theorem 3, comparing norms | `theorem3` | [Norms](Voting/NormComparison.lean), [51 voters in the plane](Voting/PlaneExample.lean), [endpoints](Voting/Endpoints.lean) |
| Theorem 4, election sizes | `theorem4` | [Classification](Voting/ElectionSizes.lean), [metric sizes](Voting/MetricSizes.lean), [fixed dimension](Voting/FixedDimension.lean) |
| Lemma 9, six inequalities | `lemma9` | [Price gaps](Voting/PriceGaps.lean), [six tests](Voting/Six.lean) |
| Proposition 4, three-candidate test | `proposition4` | [Equalizer](Voting/Equalizer.lean), [repair](Voting/Repair.lean), [crossing and uniqueness](Voting/Cross.lean) |

The [guide](GUIDE.md) lists the claims without a number, explains how to read the Lean statements, and says where a Lean proof differs from the paper.

## Build

Run these commands here with Git and Elan on the path. A first build needs access to the pinned Lean toolchain and the Mathlib packages. The optional Mathlib cache speeds up the build.

```sh
lake exe cache get
lake build
lake env lean -DautoImplicit=false Audit.lean
lake env lean -DautoImplicit=false ProofMap.lean
```

[Audit.lean](Audit.lean) checks the axioms of every declaration, and [ProofMap.lean](ProofMap.lean) checks which results each proof uses. The [guide](GUIDE.md#verification) describes the full verification.

## Citation

```bibtex
@misc{anunrojwong2027geometry,
  author = {Jerry Anunrojwong},
  title  = {The Value of Geometry in Ordinal Voting},
  year   = {2027},
  note   = {SSRN working paper 7891878},
  url    = {https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7891878}
}
```
