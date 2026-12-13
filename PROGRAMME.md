# Owned choice research programme

## Where to start

The lead paper is **What can one player observe?** Start with the two triangles
on page one of `overleaf/reading/observation.pdf`. The pictures agree on every
possible winner and every mixture of two winners. A player who can put the game
inside one larger game can tell whether the middle is missing.

For finite games of private commitments followed by complete disclosure
with no persistent private state,
let E be its set of sequential-equilibrium winner distributions. With at least
three players, G can replace H without losing any positive answer to a fixed
player's possible-victory question precisely when E(H) is contained in E(G).
The same player can run all the tests, even if she never wins inside either
component. Independent randomization, fixed winner rewards and disclosure at
each boundary are essential to the proof. Section 12 now treats one private
bit that survives disclosure. Section 10.1 settles the cost of independent
errors in the answers. Neither extension allows correlated recommendations
or changing a component’s rewards.

## Reading order and status

The four articles share proof sources with the technical report. The printed
drafts, archive and build instructions are in the separate Overleaf checkout.
The PDFs in the table are in `overleaf/reading/`.

| Article | What to look for | Proof status |
| --- | --- | --- |
| `observation.pdf` | One observer, a single simultaneous pair on the path to the hole, and sharp bounds on precision queries. Possible victory is ∃ℝ-complete. Comparing games is Π₂ℝ-complete when the role count varies. | Lean verifies full abstraction, the one-pair bound for binary tests, exact rational point tests and the finite reconstruction bounds. Lottery size, comparison complexity, noise and private information have written proofs. |
| `basis.pdf` | Every small group of generators can satisfy all the rules although the whole algebra violates a grid equation. | Core and full-signature countermodels in Lean. Forgetting symbols gives the intermediate signatures directly. |
| `recognition.pdf` | How a quantified formula fits inside an explicitly listed operation table. | The core machine-level PSPACE classifications are audited. Extension to constants, permutations and status tables is a written reduction. |
| `reset.pdf` | A fallback system is encoded by feasible orders. One guarded owner still permits polynomial comparison and has a sharp five-variable basis. | See the report verification appendix for the reset, one-owner and circuit theorems. |

The November combined edition is frozen in `overleaf/archive/2026-11-24/`.
The revised synthesis and technical report remain `main.tex` and `tr.tex`.
The articles overlap these texts. They are working drafts, with no claim of
independent publication or external review.

## Full abstraction verified — 13 December 2026

The [Report audit](Report.lean) states the full abstraction results as
`disclosed_compact`, `disclosed_observation_order`, `disclosed_pair_experiments`,
`disclosed_full_abstraction` and `disclosed_public_insufficient`. The new
point test and reconstruction results entered the audit at `7aa86d8`.

1. [Correspondence](KFOL/Rounds/Correspondence.lean) identifies sequential
   equilibrium with the disclosed stage recursion. [Observation](KFOL/Rounds/Observation.lean)
   proves monotonicity in arbitrary contexts and rational separation.
   [CompactValues](KFOL/Rounds/CompactValues.lean) proves compactness of
   the actual values, including continuation choices off the equilibrium path.
2. [PairGate](KFOL/Rounds/PairGate.lean) treats both mixed deviations and
   all-stay acceptance. [PairExperiment](KFOL/Rounds/PairExperiment.lean)
   traces all successful public tests back to the same equilibrium law.
3. [PairLotteries](KFOL/Rounds/PairLotteries.lean) constructs arbitrary
   rational lotteries from winner leaves by splitting support and using
   two players who prefer opposite continuations. [PairConstruction](KFOL/Rounds/PairConstruction.lean)
   builds the exits and defines the one-hole grammar `Experiment`.
4. [FullAbstraction](KFOL/Rounds/FullAbstraction.lean) selects close
   thresholds with enough slack for the exits, then transfers the answer
   to any fixed observer, including one with zero share. The Lean proof
   chooses the slack by density. The paper uses a grid to bound the cost.
5. [Boundary](KFOL/Rounds/Public/Boundary.lean) proves that replacing a
   compact set by a subset containing its boundary preserves possible
   winners through public binary choices. Even repeated uses work, with
   arbitrary closed side games. [Simplex](KFOL/Rounds/Public/Simplex.lean)
   constructs a pair of actual public trees witnessing necessity for every
   K at least three. Both proofs entered the audit at `dad8c2d`.
6. [PointTests](KFOL/Rounds/PointTests.lean) proves `disclosed_exact_point`.
   Pick any rational distribution in advance. A single experiment asks
   whether that exact distribution is available in some equilibrium.
   Even a certain win can be tested. The observer need never win inside
   the component and the other equilibrium laws can be irrational.

### Try the experiment

In the triangle example the last player can take twelve units for certain.
The other two can keep the game if they both stay. All three need at least
twelve units, which uses up the thirty-six units available. Every exit
from the simultaneous round pays the last player less than twelve units,
so mixing on a tie cannot rescue a component missing the equal split.

```sh
python3 checks/rounds/missing_point.py 12 12 12
python3 checks/rounds/missing_point.py 18 18 0
python3 checks/rounds/missing_point.py
```

The [example checker](checks/rounds/missing_point.py) computes the vertices
of the mixed best-response rectangles using fractions. The default run
finds a single passing law among 703 grid points. The [other checks](checks/rounds/observations.py)
cover the alternative three-player exits and public support families.

### How expensive can a lottery be?

Count simultaneous nodes in an explicit tree, with at most two active
players per round and two actions each. The written proofs in Section 9
give two very different answers.

* Forcing a particular player's share to be 1 − 1/m requires exactly
  m − 1 simultaneous nodes, even with extra players. Thus the linear
  worst-case cost in m for dyadic lotteries is sharp at fixed K.
* With three players, a tree with n simultaneous nodes can force a
  probability whose reduced denominator takes exponentially many bits.
  All three shares can stay bounded away from zero. With two players
  the bit length grows at most linearly.

The [arithmetic check](checks/rounds/lottery_size.py) tests the local
cost inequality and computes the first sixteen steps of the construction.
The proof for all sizes uses a choice among four small exit games to
control cancellation in the fractions.

### How many answers does reconstruction take?

Write L(n) for the number of ways of dividing n identical units among
K players, or binomial(n + K − 1, K − 1). Each answer is an existential
bit about a possible victory. The error is Hausdorff distance between
sets of equilibrium laws, measured in total variation.

* [Precision](KFOL/Rounds/Precision.lean) gives one fixed list of L(n)
  experiments for n > K(2K + 1). Reserve one unit at the largest entry
  of each allocation. This gives one choice of the public offers that
  works for all laws rounding to that allocation. Return the allocations
  with a yes, each divided by n. The error is at most K/(n + K − 1).
  For three players, 496 questions suffice for error 3/32.
* [Coordination](KFOL/Rounds/Coordination.lean) and
  [Packing](KFOL/Rounds/Packing.lean) give a family of games realizing
  all subsets of L(m) points. One question per point recovers the subset.
  For error below 1/(6m + 8), any binary protocol needs at least L(m)
  answers, even if adaptive and randomized with success above one half
  on every game. For this family the bound is exact.
* For unrestricted games with fixed K the two counts have the same order,
  ε^−(K−1). Lean checks the finite inequalities with a finite random seed.
  The written proof averages over arbitrary random choices and derives the
  asymptotic order. Its three-player example describes every extra mixed
  law by adding reciprocals of the two deciding players’ probabilities.

The audit names are `disclosed_list_length`, `disclosed_reconstruction`,
`disclosed_packing`, `disclosed_query_lower` and `disclosed_randomized_lower`.
The [three-point example](checks/rounds/three-point-game.html) is an
interactive HTML fragment for the m = 1 case in Section 10. The switches
select the grid points. Empty circles show omitted points and diamonds
show the additional equilibria from mixing.

## When one bit survives every release

A fixed group knows the same bit. Everyone else sees only public history.
Menus are public, the tuple is fully disclosed and a terminal winner can
depend on the bit. The [UniformEquilibrium note on one private bit](https://github.com/elazarg/UniformEquilibrium/blob/19de91ac89d01245c41b415868c1570a9f620372/docs/design/PERSISTENT_PRIVATE_BIT.md)
settles the two-boundary question for every finite number of rounds.
Pass the posterior down, testing all successors together. Pass two conditional
winner laws up. Three states can already break the local belief test.
For general finite signals one can carry common leading reach probabilities
with their orders of vanishing.

**What does the observer actually need?** Section 12 of the observation
article shows that each informed player needs both conditional shares.
For an uninformed player only the posterior average is needed. Keep all
these numbers together from a single equilibrium. Two games can have
different pairs of conditional laws yet agree in every experiment.

For three or more players with both information groups present, fix one
observer and one full-support prior. In contexts with arbitrary finite
menus, inclusion of these records at every belief suffices for preserving
possible victory. It is necessary at every interior belief. In particular
this gives full abstraction when all endpoint records are limits of
interior ones. The example at the end of Section 12 shows why the
restriction matters. A player who knows the bit can profit by deviating
in a state everyone else considers impossible.

[The mixed open-game note](https://github.com/elazarg/UniformEquilibrium/blob/19de91ac89d01245c41b415868c1570a9f620372/docs/design/MIXED_OPEN_GAMES.md)
strengthens the source refutation. Two binary decisions and a payoff
rescaling contradict the other intended laws with fixed-input tests.
Keeping a joint law of input and continuation gives a symmetric monoidal
category. For affine coplay and expected-utility tests, input masses and
input-indexed first moments suffice and binary affine probes recover
them. The report's open-game appendix distinguishes these ex ante
incentives from sequential rationality after an unreached history.

## Noisy reconstruction and deferred questions

Write N = ε^−(K−1). At fixed independent flip probability strictly
between zero and one half, with a fixed positive success target below
one, the worst-case number of answers is **Θ(N(1 + log(N)/r))**
for up to r independently played occurrences per answer. This counts
answers, allowing arbitrary finite surrounding menus.

* The equilibrium storage notes (ES1–4) filter out all extra mixed laws
  with one public choice. Each one-use question then asks whether a pool
  meets the selected subset, unless it is constant. A yes with r uses
  needs at most r points to witness it, giving the adaptive lower bound.
* Section 10.1 supplies the matching construction. One experiment tests
  an arbitrary monotone function of a block of threshold answers by
  enforcing linear constraints on a player's mixed action. Use one copy
  per bit. Learn the block's number of ones, then ask coded questions
  on that weight layer. Every question on a single layer extends to a
  monotone one. Logarithmically many occurrences suffice to restore
  linear cost in N.
* ES5–6 count memory under a different observation protocol. A machine
  sees the filtered game as a symbol before learning a point address.
  Successive pairs can differ but their membership bits agree. For d
  points and d+1 states, forbidding false positives caps worst-case
  detection at 1/d forever. One extra state or allowing fixed two-sided
  error permits high confidence in order d pairs. Determine the rate
  at which a permitted false-positive probability can vanish while
  retaining linear time with d+1 states.

The source notes in the sibling directory
`../fresh/complexity/equilibrium-storage/` were read at SHA-256 prefixes
`4fe370546b921ff3` (README.md) and `9a9fb08cbd8da625` (addresses.md).
Their finite checks are `check_storage.py` and `check_addresses.py`.
The independent [KFOL checks](checks/rounds/extensions.py) cover all
four-bit monotone predicates except constants and the private-bit
exit margins on simplex grids through six players.

## Next verification targets

1. **Three-player formula.** The audited lower bound needs only an upper
   bound on each mixed outcome. Verify the stronger formula for all laws
   by deriving the two indifference equations separately and inducting
   over the selected points. Check that every nonempty subset occurs,
   allowing different subsets to give the same law.
2. **Lottery size.** Prove the vertex bound by selecting one equilibrium
   recursively. Then formalize the denominator growth estimate separately
   from the mixed-stage calculation. The construction only needs a choice
   of k between 1 and 4 and elementary bounds on common factors.
3. **Complexity.** Separate the numerical reduction from the game syntax.
   Prove the exact-payoff selector for the three-active-role test and a
   size bound for the modular lottery compiler. The one-pair result concerns
   experiments. It does not by itself limit the menus of the tested games.
4. **Noise and private information.** Verify the monotone test first,
   including the off-path choices at its deviation cells. For the bit
   extension formalize cancellation of an uninformed player's unused
   action before taking posterior limits. Then check the partial departure
   inequality separately from the endpoint consistency lemma.

## Questions that could change the lead result

| Priority | Question | Next discriminating test |
| --- | --- | --- |
| 1 | How small can the experiment itself be? | The grid construction costs O(KN) nodes per test. The exact lottery lower bound applies to its exits. It leaves open whether a different test can avoid forcing extreme probabilities. Look first at singleton values near a vertex. |
| 2 | How hard is comparison for exactly three roles? | The exact-payoff selector gives co-∃ℝ hardness for equality and both ∃ℝ and co-∃ℝ hardness for inclusion. The Π₂ℝ lower bound uses separate visible coordinates. Try a bounded-dimensional projection problem or an upper bound exploiting the planar simplex. |
| 3 | Does Boolean syntax inside the games preserve the complexity bounds? | The separation tests are Boolean. The hardness games use large simultaneous menus. Serialization that discloses an earlier bit changes later incentives. Require a polynomial explicit tree and equality of the relevant outcome sets. |
| 4 | Which public support families arise? | The closure gives 2, 11 and 89 families for two, three and four players. The graph theorem settles all families without higher faces. Next classify families with triangular faces. The complete four-vertex graph alone is impossible, while the full tetrahedron occurs. |
| 5 | What do contexts detect at certainty? | Keep the supported state fixed and vary jointly attainable null-type payoffs. Can one informed player's deviation test all of them together? Start with one informed player, then two. Section 12 rules out simply dropping null shares. |
| 6 | Can binary menus realize the same noisy tradeoff? | The monotone test uses one column per minimal certificate. Replacing that action with public binary choices can reveal the certificate before the row is committed. |

For the comparison result, use the closed-cube theorem in
[Schaefer and Štefankovič, v6, Proposition 2.18](https://arxiv.org/pdf/2210.00571v6)
and the signed bilinear game in
[Berthelsen and Hansen, Propositions 2–3](https://arxiv.org/pdf/2001.05196).
The revised closed-domain statement matters. A reduction from open inequalities
alone would leave a gap.

## Other active lines

* **Recognition from succinct lists.** Explicit tables are settled. For
  prime lists the report gives an exponential-space upper bound and
  EXPTIME hardness at four or more owners. Work first on an exponential-time
  representation of reachable offer histories. Any proposed compression must
  handle the distinguishable histories in the report. Keep the three-owner
  problem separate from the one-positive-query lower bound.
* **Certificates.** Find unconditional superlinear lower bounds on distinct
  residuals for failed probes. Count different residual problems after sharing,
  not repeated nodes of a derivation. The complexity barrier in
  `sections/appendix-core-table-recognition.tex` is conditional.
* **Bases.** The all-owner problem is settled even with constants or
  permutations. Minimize the finite countermodels for a variable bound and
  isolate the part of the grid argument that needs three distinct owners.
  For guarded choice, optimize the number of identities while keeping the
  proven five-variable bound. Thirty-six is an upper bound on the number.
* **Public games.** The corrected [Nash repair](KFOL/Strategic/NashWinners.lean)
  preserves the reached leaf address, including repeated winner labels.
  The report also gives a written extension to independent mixtures over
  complete plans, preserving the entire leaf law. Formalize the conditioning
  step for reached children, then test whether correlated recommendations
  admit an analogous repair with an explicit obedience condition.
* **Logic and disclosure.** For three or more states ask which relative
  tremble rates a winner observer can detect. The three-state obstruction
  concerns consistency. A separation result for winner observations
  also needs a context turning inconsistent beliefs into different
  possible victories.

## Reproducibility

Run `make check`, `lake build KFOL.Audit KFOL.Audit.Algebra` and all four
Python scripts in `checks/rounds/` here. With the separate paper checkout
present, run `make paper papers`. Check the updated cross-reference snapshots
and the six PDFs. When a question is resolved, replace its entry with the
result, source and evidence, and remove superseded attempts from the active
report. Keep both repositories committed and pushed.
