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
All source names in this table are relative to its root.

| Article | What to look for | Proof status |
| --- | --- | --- |
| `observation.pdf` | One observer, a three-player simultaneous decision, public tests for the other coordinates and two decisions to transfer the answer. Possible victory is ∃ℝ-complete. Comparing games is Π₂ℝ-complete when the role count varies. | Written proofs in `sections/round-*.tex`. Partial Lean coverage below. |
| `basis.pdf` | Every small group of generators can satisfy all the rules although the whole algebra violates a grid equation. | Core and full-signature countermodels in Lean. Forgetting symbols gives the intermediate signatures directly. |
| `recognition.pdf` | How a quantified formula fits inside an explicitly listed operation table. | The core machine-level PSPACE classifications are audited. Extension to constants, permutations and status tables is a written reduction. |
| `reset.pdf` | A fallback system is encoded by feasible orders. One guarded owner still permits polynomial comparison and has a sharp five-variable basis. | See the report verification appendix for the reset, one-owner and circuit theorems. |

The November combined edition is frozen in `overleaf/archive/2026-11-24/`.
The revised synthesis and technical report remain `main.tex` and `tr.tex`.
The articles overlap these texts. They are working drafts, with no claim of
independent publication or external review.

## First priority — verify the separating context

1. **Done in Lean.** The actual serial SE recursion is in
   [Correspondence](KFOL/Rounds/Correspondence.lean). The earlier
   [pair theorem](KFOL/Rounds/Scalar/PairFullAbstraction.lean) works with a
   third observer. [Observation](KFOL/Rounds/Observation.lean) proves
   inclusion through arbitrary contexts, including repeated holes, and
   rational separation of a point from a nonempty compact set of distributions.
   The latter theorem takes compactness as a hypothesis.
2. **Next formalization.** Express the value set in real probability coordinates.
   Prove compactness by induction using a closed set of continuation choices,
   mixed profiles and weak pure-deviation inequalities, then a continuous image.
   Keep a separate continuation witness for every tuple, including zero-weight
   tuples. Finish when `rational_threshold` applies directly to the game's
   value set without a caller supplying compactness.
3. **In parallel with the compactness argument**, formalize the three-player
   stay/leave table in `sections/round-observation.tex`. Reduce the incentive
   proof to the nine unilateral comparisons per triple against nonempty departure sets
   and the all-stay inequality. The two cases
   are a certain departure and strictly positive stay probabilities. Check
   both the lower bound on the helper's failure payoff and exact isolation
   when the active mass is fixed. Instantiate each exit with the Boolean
   lotteries in [Synthesis](KFOL/Rounds/Scalar/Synthesis.lean).
4. **Connect the pieces.** At each added public decision prove that positive
   mass for the designated winner has a witness in the child. Preserve lower
   bounds for untested coordinates when tracing that witness backwards.
   Test the zero-share observer and tied decisions. Count holes syntactically,
   since the current Lean context type permits repetition. Close the theorem
   with only the role count, observer and two games as parameters. Audit it
   before changing the verification status.

The [independent check](checks/rounds/observations.py) uses exact fractions.
It checks the payoff inequalities, pure equilibrium outcomes on selected
continuations and the finite public closures through four roles. It does not
enumerate mixed equilibria or certify an asymptotic reduction.

## Questions that could change the lead result

| Priority | Question | Next discriminating test |
| --- | --- | --- |
| 1 | Can every separating experiment use at most two active roles per round? | Preserve the zero-share observer and exact treatment of ties. A proposed two-party simulation must rule out all mixed false positives. A lower bound needs an invariant preserved by every two-active-role round and a pair with different distribution sets. |
| 2 | How hard is comparison for exactly three roles? | The exact-payoff selector gives co-∃ℝ hardness for equality and both ∃ℝ and co-∃ℝ hardness for inclusion. The Π₂ℝ lower bound uses separate visible coordinates. Try a bounded-dimensional projection problem or an upper bound exploiting the planar simplex. |
| 3 | Does Boolean syntax inside the games preserve the complexity bounds? | The separation tests are Boolean. The hardness games use large simultaneous menus. Serialization that discloses an earlier bit changes later incentives. Require a polynomial explicit tree and equality of the relevant outcome sets. |
| 4 | Which public support families arise? | The closure gives 2, 11 and 89 families for two, three and four players. The graph theorem settles all families without higher faces. Next classify families with triangular faces. The complete four-vertex graph alone is impossible, while the full tetrahedron occurs. |
| 5 | How many precision tests are needed? | The current grid uses at most K(N+1)^(K−1) tests of O(KN) nodes each for total variation error (K−1)/N. Seek a lower bound using packings of realizable sets. Distinguish one-shot tests from adaptive queries. |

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

Run `make check`, `lake build KFOL.Audit KFOL.Audit.Algebra` and
`python3 checks/rounds/observations.py` here. With the separate paper checkout
present, run `make paper papers`. Check the updated cross-reference snapshots
and the six PDFs. When a question is resolved, replace its entry with the
result, source and evidence, and remove superseded attempts from the active
report. Keep both repositories committed and pushed.
