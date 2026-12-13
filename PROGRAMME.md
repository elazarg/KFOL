# Owned choice research programme

## Where to start

The lead paper is **What can one player observe?** Start with the two triangles
on page one of `overleaf/reading/observation.pdf`. The pictures agree on every
possible winner and every mixture of two winners. A player who can put the game
inside one larger game can tell whether the middle is missing.

For any finite game of private commitments followed by complete disclosure,
let E be its set of sequential-equilibrium winner distributions. With at least
three players, G can replace H without losing any positive answer to a fixed
player's possible-victory question precisely when E(H) is contained in E(G).
The same player can run all the tests, even if she never wins inside either
component. Independent randomization, fixed winner rewards and disclosure at
each boundary are essential to the proof. It does not handle secrets carried
between rounds, correlated recommendations or arbitrary changes to the rewards.

## Reading order and status

The four articles share proof sources with the technical report. The printed
drafts, archive and build instructions are in the separate Overleaf checkout.
The PDFs in the table are in `overleaf/reading/`.

| Article | What to look for | Proof status |
| --- | --- | --- |
| `observation.pdf` | One observer, a single simultaneous pair on the path to the hole, and sharp bounds on precision queries. Possible victory is ∃ℝ-complete. Comparing games is Π₂ℝ-complete when the role count varies. | Full abstraction and sufficiency of one pair verified in Lean. Necessity, query bounds and complexity have written proofs. |
| `basis.pdf` | Every small group of generators can satisfy all the rules although the whole algebra violates a grid equation. | Core and full-signature countermodels in Lean. Forgetting symbols gives the intermediate signatures directly. |
| `recognition.pdf` | How a quantified formula fits inside an explicitly listed operation table. | The core machine-level PSPACE classifications are audited. Extension to constants, permutations and status tables is a written reduction. |
| `reset.pdf` | A fallback system is encoded by feasible orders. One guarded owner still permits polynomial comparison and has a sharp five-variable basis. | See the report verification appendix for the reset, one-owner and circuit theorems. |

The November combined edition is frozen in `overleaf/archive/2026-11-24/`.
The revised synthesis and technical report remain `main.tex` and `tr.tex`.
The articles overlap these texts. They are working drafts, with no claim of
independent publication or external review.

## Full abstraction verified — 13 December 2026

The formal result is in [FullAbstraction.lean](KFOL/Rounds/FullAbstraction.lean),
at revision `2f179a3`. The [Report audit](Report.lean) states the exact four
claims under `disclosed_compact`, `disclosed_observation_order`,
`disclosed_pair_experiments` and `disclosed_full_abstraction`.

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

## Next verification targets

1. **Necessity.** In the affine hyperplane of total mass one, prove that
   boundary containment survives a public decision with arbitrary side
   continuations. The key case extends a tied segment from a rival through
   an interior point to the boundary. Combine with actual public trees for
   the simplex and its boundary, for every K at least three.
2. **Optimal precision.** The written upper and lower bounds now match at
   order ε^−(K−1) for fixed K. First verify the reconstruction algorithm
   and its rounding bound. Then formalize the diagonal coordination game
   that encodes an arbitrary subset of a grid while keeping all additional
   mixed outcomes away from the grid. The lower bound is for deterministic
   adaptive yes-or-no queries.
3. **Complexity.** Separate the numerical reduction from the game syntax.
   Prove the exact-payoff selector for the three-active-role test and a
   size bound for the modular lottery compiler. The one-pair result concerns
   experiments. It does not by itself limit the menus of the tested games.

## Questions that could change the lead result

| Priority | Question | Next discriminating test |
| --- | --- | --- |
| 1 | Can dyadic lotteries use sublinear size in their denominator? | Balancing the split around a largest mass gives O(Km) nodes for dyadic denominator m, and O(KN) per experiment on a dyadic grid. Already for a scalar law, seek a shorter construction or a denominator bound for a given tree size. |
| 2 | How hard is comparison for exactly three roles? | The exact-payoff selector gives co-∃ℝ hardness for equality and both ∃ℝ and co-∃ℝ hardness for inclusion. The Π₂ℝ lower bound uses separate visible coordinates. Try a bounded-dimensional projection problem or an upper bound exploiting the planar simplex. |
| 3 | Does Boolean syntax inside the games preserve the complexity bounds? | The separation tests are Boolean. The hardness games use large simultaneous menus. Serialization that discloses an earlier bit changes later incentives. Require a polynomial explicit tree and equality of the relevant outcome sets. |
| 4 | Which public support families arise? | The closure gives 2, 11 and 89 families for two, three and four players. The graph theorem settles all families without higher faces. Next classify families with triangular faces. The complete four-vertex graph alone is impossible, while the full tetrahedron occurs. |
| 5 | How does a noisy answer change reconstruction? | Specify whether noise affects an existential answer or an observed play. A sample from one equilibrium cannot in general reveal other equilibria. Start with independent flips of the existential bit and compare with repeated queries. |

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
* **Logic and disclosure.** Test one persistent private bit across two
  boundaries before attempting a general interface. Record joint conditional
  laws and consistency requirements. The known counterexamples to the
  proposed mixed open-game category in README exclude those composition laws
  as a shortcut.

## Reproducibility

Run `make check`, `lake build KFOL.Audit KFOL.Audit.Algebra` and both
Python scripts in `checks/rounds/` here. With the separate paper checkout
present, run `make paper papers`. Check the updated cross-reference snapshots
and the six PDFs. When a question is resolved, replace its entry with the
result, source and evidence, and remove superseded attempts from the active
report. Keep both repositories committed and pushed.
