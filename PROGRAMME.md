# Owned choice and equilibrium observation

A game awards one prize to one of its players. Put the game inside a
larger game and ask whether a fixed observer can win with positive
probability in some equilibrium. What information about the component
can this question reveal?

The answer changes twice. On public trees the possible winners suffice
for pure subgame-perfect play. When simultaneous choices are revealed at
the end of each round, the observer can recover the **whole set of
equilibrium winner distributions**. If a private state survives disclosure,
a distribution at the current prior no longer describes the component.

## Reading guide

The public checkout contains the proofs in Lean, statement indexes,
executable examples and this account of the results. The paper sources
and reading copies live in a separate Overleaf project. The six articles
share proofs with the technical report. Each row identifies the natural
place to read a result.

| Manuscript | Question | Main result |
| --- | --- | --- |
| `observation.tex` | What can one player observe? | Inclusion, tests of relations on several distributions, realization by one round and the cost of doing so |
| `measurement.tex` | What does it cost to learn the set? | Tree size, sharp three-player precision, and the tradeoff between noise and repeated uses |
| `bit.tex` | What changes with a second informed player? | A comparison for finite private states and a separating test uniform over priors |
| `basis.tex` | Can all valid equations follow from finitely many? | A grid obstruction for the core and all intermediate signatures through the full one |
| `reset.tex` | When does a fallback matter? | Antimatroids, circuit sharing, and nine equations for one guarded owner |
| `recognition.tex` | Can an explicit operation table be played? | PSPACE-completeness, including explicit source probes |

The synthesis `main.tex` develops public choice. The report `tr.tex`
contains the proofs, stronger results on succinct input and fixed-rank
public games, and a verification appendix. The dated November edition
remains an archive. The [README](README) gives build instructions.

## From one observation to a set of laws

Let E(G) be the set of winner distributions, or laws, in behavioral
sequential equilibria. Every player values only her own probability of
winning. Players commit independently and all actions are disclosed
before the next round. Each continuation selects a law, including after
an action tuple of probability zero. Take any mixed Nash equilibrium of
the table of selected laws and return their expectation. This computes
E(G) exactly.

For K ≥ 3, every positive answer for G survives replacement by H
precisely when E(G) ⊆ E(H). Even an observer who never wins inside
either game suffices. A separating experiment uses one occurrence,
public binary choices and simultaneous binary pairs. Only one pair
need lie on the path to the occurrence. With public choices alone,
a triangle and its boundary can be indistinguishable.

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

### Which questions can a single experiment ask?

With r occurrences the observer can ask whether r independently
chosen laws satisfy a given rational semialgebraic condition. These
are exactly the questions for arbitrary finite menus. For example, two
occurrences can ask for two distinct laws of the same game. Each extra
occurrence adds power. The construction puts each hole in a single cell.

One input needs at most two players moving together. Two distinct
inputs can require K−1 in one surrounding round. Moving probability
between two inactive players does not change any active player's
incentives. In two cells those changes can cancel. The lower bound
constructs a relation for which no change of coordinates in the two
subtrees can avoid this problem.

### What sets can a game produce?

For K ≥ 3 the answer is every nonempty compact subset of the simplex
that is semialgebraic over the rationals. A single round with a
deterministic winner in each cell suffices, even for a set with no
rational point. Replacing an n-node tree by one round can require
**doubly exponentially many cells** at fixed K, and that order suffices.

Restricting every round to two active players gives a useful boundary.
If every equilibrium has a certain winner, that winner is unique, even
with arbitrarily large menus. Yet binary pairs and public choices
realize every finite list of rational laws with a common support.
One can also arrange that an extreme share has algebraic degree
exponential in the size of a three-player binary tree.

### What does it cost to decide?

| Explicit game trees | Possible victory | Implication and equivalence |
| --- | --- | --- |
| Arbitrary menus, fixed K ≥ 3 | ∃ℝ-complete | Equivalent to inclusion and equality of quadratic cube projections onto K−1 coordinates |
| Binary pairs, fixed K ≥ 3 | NP-hard | Π₂ᴾ-hard |
| Variable K, even binary pairs | ∃ℝ-complete | Π₂ℝ-complete |

The fixed-dimensional projection problems are in Π₂ℝ and are each
Π₂ᴾ-hard, ∃ℝ-hard and co-∃ℝ-hard. In the reduction to games with
arbitrary menus, a third player can challenge a false equation. The
law produced by a challenge is common to both games, so the comparison
still works for an empty projection. Even with binary pairs and three
players, comparing a sum of square roots with an integer reduces to
each decision problem.

## Measuring an unknown game

The oracle answers an existence question in a new game each time.
Watching plays of a single selected equilibrium can miss other laws
forever. Accuracy means Hausdorff distance at most ε in total variation.

* Forcing a share of 1−1/m costs exactly m−1 simultaneous binary
  pairs even with free public choice. Testing membership of a law
  with denominator m costs only O(log m) nodes at fixed K.
* With $N = \varepsilon^{-(K-1)}$, a fixed list of order N questions
  of size O(log N) suffices. The count, maximum size and total size
  are optimal in order even with randomization and adaptation. With
  three players the leading number of questions is 1/(6ε²). A
  three-coloring gives a packing and a cover of the simplex.
* Independent flips at a fixed rate between zero and one half change
  the count to order N(1 + (log N)/r), where r bounds the number of
  copies per reply. Binary pairs suffice for this count. With menus
  of bounded size depending on K the optimal total size is of order
  N log N (1 + (log N)/r). The leading cost on the filtered finite
  family accounts for both information per reply and how often each
  deletion changes a true answer.

In the [three-point example](checks/rounds/three-point-game.html)
the switches select grid points. The diamonds are extra equilibrium
laws produced by mixing. The filtering construction removes those
laws while keeping a fixed alternative and all selected points.

## Persistent private information

Suppose some players know the entire state and at least one sees
only the public history. A terminal reward can depend on the state.
To describe a continuation, approach a posterior by weights of the
form $c_d t^{r_d}$ as $t$ tends to zero. Record each informed player's
share in each state, and each uninformed player's average.

With **one informed player**, the order of likelihood classes and
the relative weights within each tie suffice. A replacement must
match the record exactly except for the informed player's share in
a uniquely least likely state, which may decrease.

With **two or more informed players**, exact matching is necessary.
Ratios of products of equally many weights matter. A state with
vanishing probability can still be compared with a product of two
other likelihoods. When comparison fails, a single context separates
the games simultaneously at every full-support prior. The report
also treats additional partially informed players in the presence
of two fully informed players and an uninformed one.

## Public choice and the cost of representation

* Full and core choice have no finite equational basis at K ≥ 3.
  Reset, which keeps a unique winner and otherwise adds the fallback,
  is more tractable. Adding a single owner's guarded choice admits
  nine irredundant laws using five variables. Four variables cannot
  suffice. A separate eight-law list trades one extra variable for
  one fewer law. Irredundancy concerns deletion from the given list.
* Recognition from explicit operation tables or explicit source probes
  is PSPACE-complete. With only complete canonical prime lists it is
  EXPSPACE-complete at every fixed K ≥ 3, even with bounded prime
  width. The latter problems take exponential space in the arity
  and admit no subexponential-space algorithm in that parameter.
* With mixed play on public trees the possible winner laws form unions
  of simplex faces. At fixed maximum support size, a finite description
  gives recognition and small realizations. For rank two and one use
  per question, noise raises identification cost from order K to
  order K log K. At rank three both costs have order K².

## Evidence and reproduction

Run `make check`, `lake build KFOL.Audit KFOL.Audit.Algebra` and
`make check-examples`. [Paper.lean](Paper.lean) and
[Report.lean](Report.lean) give the exact statements checked at the
two entrypoints. The appendix on verification maps paper statements
to them. In particular the following distinctions matter.

| Topic | What the Lean proofs establish | Additional written work |
| --- | --- | --- |
| Bases | Nonfinite basis, five-variable lower bound and nine-law completeness | The shorter six-variable list and the finite independence witnesses |
| Table recognition | Machine-level PSPACE results for explicit inputs | Logspace refinements and EXPSPACE for prime lists |
| Tests | Full abstraction, one-pair separation and rational membership | Sharp numbers of active players for arbitrary relations |
| Comparison | Quadratic feasibility, projection inclusion and equality via actual deterministic rounds | Complexity bounds, binary reductions, arbitrary compact sets and flattening |
| Measurement | Reconstruction bounds, filtered law sets, finite rational menus and the bound on changed deletions | Asymptotic sharp costs and noisy coding |
| Private information | The disclosed recursion without a persistent state | Likelihood data, separation and partial signals |

The exact example scripts use integer and rational arithmetic.
Their job is to catch mistakes in finite models, constants, tables
and deviations. They cannot certify a theorem over all inputs.

## Next research questions

The order here reflects which answers would most change the picture.

1. **Fixed-dimensional comparison.** Can inclusion of quadratic cube
   projections in the plane encode the full universal block of Π₂ℝ?
   Or does the two-dimensional output give a smaller upper bound?
   A solution transfers directly to three-player comparison. Binary
   input games present a second problem even for possible victory.
2. **Two players moving together.** Characterize which compact sets
   occur when every round has at most two active players. A single
   binary pair has rational equilibria on rational tables. The
   vertices and the irrational endpoints show how far this fact
   goes under composition.
3. **Information without a fully informed pair.** Determine the
   comparison when players see incomparable partitions and no two
   can identify the state. Begin with two crossing partitions and
   one uninformed observer. Conditional beliefs in null cells must
   be consistent with a common perturbation.
4. **Precision beyond the plane.** In four or more players, a
   packing of separated points and a cover by balls need not have
   the same density. Can adaptive questions close this gap? Can
   binary pairs attain the optimal total size under noise for
   growing r?
5. **Guarded identities.** Can a different list of eight identities
   use only five variables? The existing small models rule out
   deleting a law from the current list. A lower bound over all
   possible lists needs a different argument.

## Sources and boundaries

The [equilibrium storage notes](https://github.com/elazarg/fresh/blob/1f49661bf7ef02fa22da69f17a9b54b81c6e7745/complexity/equilibrium-storage/README.md)
supply the filtering step, likelihood argument and the one-use
noise calculation. The address protocol in the same directory asks
a different question about memory.

The [private bit note](https://github.com/elazarg/UniformEquilibrium/blob/19de91ac89d01245c41b415868c1570a9f620372/docs/design/PERSISTENT_PRIVATE_BIT.md)
gives the binary recursion. The comparison theorem asks which of
its records an observer can distinguish by possible victory.

[The mixed open-game note](https://github.com/elazarg/UniformEquilibrium/blob/19de91ac89d01245c41b415868c1570a9f620372/docs/design/MIXED_OPEN_GAMES.md)
strengthens the source refutation. Two binary decisions and a payoff
rescaling contradict the other intended laws with fixed-input tests.
Keeping a joint law of input and continuation gives a symmetric monoidal
category. For affine coplay and expected-utility tests, input masses and
input-indexed first moments suffice and binary affine probes recover
them. The report's open-game appendix distinguishes these ex ante
incentives from sequential rationality after an unreached history.
