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
and reading copies live in a separate Overleaf project. The eight articles
share proofs with the technical report. Each row identifies the natural
place to read a result.

| Manuscript | Question | Main result |
| --- | --- | --- |
| `observation.tex` | What can one player observe? | Inclusion, tests of relations on several distributions, realization by one round and the cost of doing so |
| `algebraic.tex` | What can two movers at a time produce? | Complete ranges for one share, simultaneous realization when two players always win with positive probability, and a curve requiring three actions on both sides |
| `lists.tex` | Which finite sets can pairs realize? | Sharp menu bounds, minimal lists for three fair draws, boundary lists and growth of the number of forced interior laws |
| `measurement.tex` | What does it cost to learn the set? | Tree size, sharp three-player precision, and the tradeoff between noise and repeated uses |
| `bit.tex` | What changes with a second informed player? | A comparison for finite private states and a separating test uniform over priors |
| `basis.tex` | Can all valid equations follow from finitely many? | A grid obstruction for the core and all intermediate signatures through the full one |
| `reset.tex` | When does a fallback matter? | Antimatroids, circuit sharing and sharp bounds on variables and equations for any set of guarded owners |
| `recognition.tex` | How should the rule be represented? | From logarithmic space at two owners to PSPACE for explicit tables and EXPSPACE for short conjunctions at three |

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

More generally, with r ≥ 2 separate inputs and one occurrence of each,
there is a test forcing at least r^(K−1) cells in a single round.
If player j has aⱼ actions there, the sum of the shortfalls
max(0, r − aⱼ) is at most r−1. For fixed r and large K, low-degree
equations of polynomial length already force this cost.

### What sets can a game produce?

For K ≥ 3 the answer is every nonempty compact subset of the simplex
that is semialgebraic over the rationals. A single round with a
deterministic winner in each cell suffices, even for a set with no
rational point. Replacing an n-node tree by one round can require
**doubly exponentially many cells** at fixed K, and that order suffices.

Restricting every round to two active players gives a useful boundary.
Every game has a [rational law](KFOL/Rounds/Filtering/RationalVertex.lean)
that can be chosen to pay at least two players, unless one player
wins for certain in all equilibria. The proof picks rational
equilibria with the same support as given ones in a single table,
then chooses the entries of successive tables to avoid vertices.
Two distinct certain wins force a nontrivial segment of laws starting
at one of them. If nobody else can win, they force
[the whole edge](KFOL/Rounds/Filtering/WholeEdge.lean).

### What can the chances of a single player be?

Suppose only two players ever win. The first can have exactly
two chances of winning, $1/2$ and $1/\sqrt{2}$. The second
chance can be irrational even though every round has a rational
equilibrium whenever its entries are rational. Replace $1/2$ by
zero and the pair is impossible. If a third player can win too,
the same pair of chances becomes possible again.

For one player's probabilities in $[0,1]$ the complete answer is **any finite
union of closed intervals with algebraic endpoints, provided the
union contains a rational number below one**, and also the singleton $\{1\}$.
Intervals may be singletons. Three players and binary choices
suffice. If only the first two can win, a set with several points
needs a rational point strictly inside the edge, and a set with
both endpoints must fill the edge. These conditions suffice too.

The key is a change of partner. Start by letting one player tie
between two lotteries, so that a share $x$ ranges over an interval.
A pair can act twice and exactly undo the change in one share.
Changing the partner halfway through a sequence of six rounds
restores $x$ and adds a multiple of $1/(x-p)$, plus a constant,
to a second share. Repeat for each pole of a rational function.
A public decision then tests the sign of a polynomial at $x$.
Every real algebraic number of degree $d$ in the unit interval
can be the smallest or largest chance, using at most $6d$ simultaneous
rounds with rational lotteries. In the opposite direction, the
degree of an extremal probability can be exponential in tree size.
The [exact examples](checks/rounds/algebraic.py) check the changes
of coordinates, the next selection step and the sum comparison.

### When can two winning probabilities trace a curve?

Suppose two particular players have positive shares everywhere
on a compact set of distributions that is semialgebraic over the
rationals. Then **a rational point is necessary and sufficient**
for the set to be realized by a pair game. Only one round needs
more than two actions, and it can be the first. The other players
can have zero chances at some points or even throughout.

In that round the two movers announce numbers by mixing. We
check products using independence. Each equation has a block
of rows and a column. A transfer between the players in a cell
appears in the balance for both its row and its column. Subtract
the two totals and the adjustable entries cancel, leaving
[one bilinear equation](KFOL/Rounds/Geometry/Transfer.lean).
This makes it possible to enforce many equations at once.

There is a sharp difference between two and three actions.
For three players, allow one mover any number of actions but
give the other only two, changing the movers as often as desired.
Every infinite set of laws then contains an arc parametrized by
rational functions, even after restricting to an open
semialgebraic region. A single round with three actions each
can instead give exactly a short arc of the smooth cubic
$w^2(x+2)=x(2x+1)$ in affine coordinates. The arc has a rational
endpoint and [no rational parametrization](KFOL/Rounds/Geometry/Cubic.lean).

Binary choices produce two regions on opposite sides of the arc.
A [three-by-three table](KFOL/Rounds/Geometry/Ternary.lean)
forces equality on their common boundary by comparing two points
coordinate by coordinate. The [exact checks](checks/rounds/curves.py)
include mixed strategies with unused actions tied for best.
Every finite algebraic sample from the arc containing the rational
endpoint can be the whole set of laws of a binary game. So the
restriction can be invisible in every such finite sample.

### Which finite lists can pairs produce?

When two players are paid throughout, they can both be given an
exit. The smallest probability each can earn by leaving specifies
a threshold. This lets a three-player game adjoin any one
algebraic law. More generally two distinct laws in any number
$K\ge3$ of players are realizable together exactly when both
are algebraic, one is a rational nonvertex, and their supports
meet if either law is irrational.

Binary pairs realize every nonempty finite list of rational laws
that pay some one player positively throughout. In three players
there are exact tests for algebraic lists with such a player and
for all algebraic triples. Ties between irrational laws can force
extra outcomes. In the exceptional case of the common-player test
four edge points require at least eight laws in total, a sharp
bound. For rational lists in which each player's nonzero share is
fixed there is a test depending only on who is paid together.

For example, the three edge midpoints of a triangle cannot be the
entire set. How many other laws must be admitted? Four with two
actions per player, three with at most three actions and two with
four or more. Adding actions can eliminate equilibria. The
[exact checker](checks/rounds/finite_laws.py) enumerates the
equilibria of all three constructions.

For binary pairs we can decide whether all three draws can be offered
within any finite list of permitted rational laws. The
[test](checks/rounds/offers.py) tries pairs of entries and uses a
constant number of membership queries per trial. All inclusion-minimal
solutions have seven or eight laws. The seven-law solutions form a
one-parameter family. The two extra edge points lie symmetrically
about one midpoint, and the two interior points are on the symmetry
axis. There are also eight-law solutions that need every entry.

The menu hierarchy continues. Prescribe n₁ ≥ n₂ ≥ n₃ ≥ 2 distinct
points on the three open edges. A finite set containing them requires
menus of at least n₂ and n₃ actions at the first nontrivial round.
Those menu bounds can be attained. The two smaller edges force at
least (2n₂−3)(2n₃−3) interior laws. When all three counts equal m,
the least possible number of interior laws lies between
$2^{\Omega(m/(\log m)^2)}$ and $(m+1)(1+\sqrt{8})^{2m}$.
If every prescribed positive share is bounded below by a fixed
constant, the lower bound improves to $2^{\Omega(m)}$.

Why so many? The table has rows and columns where either of
two outcomes can be selected independently. The proof chooses
a pattern of selections so that exchanging two row targets changes
the reciprocal payoff by their gap times a power of two and
a common factor. It uses means to keep the equilibrium mixtures
positive and differences to transmit the effect of an exchange.
A single entry links two such matrices. Moving the links gives
many changes distinct exponents of two after a rational linear
map. In a signed sum of changes with distinct exponents, the
lowest power cannot cancel. The [example](checks/rounds/scales.py)
checks the matrix identities and gives 4,096 different sums from
twelve exchanges.

For lists on the boundary the binary case has an exact test. With
no vertices the list must omit at least one edge midpoint, and
at least one open edge must have at most one point. One vertex
permits an additional family, illustrated by the [boundary
checker](checks/rounds/boundary.py). It also tests a construction
for lists with at most one zero in a given coordinate, possibly
including interior points.

Exact binary realization of **any finite rational list without a
vertex** has a polynomially checkable certificate. This includes
lists with all three fair draws. When two players each lose only
once, a list containing all three draws is realizable exactly when
it contains a minimal offer. With just one such player, an eight-law
example shows that containing an offer can fail to suffice.

The certificate extends to lists with a vertex apart from one
configuration of its incident edges. The two side cells of a table
may hide laws outside the requested list. Replacing one entry at a
time recovers enough shares to leave only linear constraints.

### What does it cost to decide?

| Explicit game trees | Possible victory | Implication and equivalence |
| --- | --- | --- |
| Arbitrary menus, even with only two movers per round, fixed K ≥ 3 | ∃ℝ-complete | Equivalent to inclusion and equality of quadratic cube projections onto K−1 coordinates |
| Binary pairs, fixed K ≥ 3 | NP-hard | Π₂ᴾ-hard |
| Variable K, even binary pairs | ∃ℝ-complete | Π₂ℝ-complete |

The fixed-dimensional projection problems are in Π₂ℝ and are each
Π₂ᴾ-hard, ∃ℝ-hard and co-∃ℝ-hard. One reduction uses a single
round where a third player can challenge a false equation. A second
uses only two movers at a time and only the first round needs large
menus. Both include a common alternative so that the comparison works
for empty projections. Even with binary pairs and three
players, comparing a sum of real algebraic numbers in the unit
interval with a rational threshold reduces to each decision problem
and to uniqueness of the law. Give each number by a dense squarefree
polynomial and a rational isolating interval. One polynomial-time
construction has just two possible answers, a fixed singleton and
the same singleton with the equal split added.

## Measuring an unknown game

The oracle answers an existence question in a new game each time.
Watching plays of a single selected equilibrium can miss other laws
forever. Accuracy means Hausdorff distance at most ε in total variation.

* Forcing a share of 1−1/m costs exactly m−1 simultaneous binary
  pairs even with free public choice. Testing membership of a law
  with denominator m costs only O(log m) nodes at fixed K. The largest
  denominator with n simultaneous binary pairs is exactly Fₙ₊₂ for
  two players. Its bit length grows like the Fibonacci numbers at
  three players and like 2ⁿ from four players on.
* With $N = \varepsilon^{-(K-1)}$, a fixed list of order N questions
  of size O(log N) suffices. The count, maximum size and total size
  are optimal in order even with randomization and adaptation. With
  three players the leading number of questions is 1/(6ε²). A
  three-coloring gives a packing and a cover of the simplex.
* Independent flips at a fixed rate between zero and one half change
  the count to order N(1 + (log N)/r), where r bounds the number of
  copies per reply. Binary pairs suffice for this count. With menus
  of bounded size depending on K the optimal total size is of order
  N log N (1 + (log N)/r). The leading cost for three players is
  sharp over all games and all copy budgets. With d = 1/(6ε²), a
  reply conveys at most C bits and changing a true answer contributes
  D nats of expected log likelihood. The separate leading lower bounds
  are d/C and d ln d/(rD). The largest relative excess over their
  maximum occurs when they agree. Its supremum over noise levels lies
  between 3.59% and 3.60%.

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
a state infinitely less likely than each of the others, which may
decrease. In the power representation its exponent must be uniquely
largest. A smaller coefficient at a tied exponent does not qualify.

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
  two equations, the minimum possible. Counting variables gives a
  different minimum. Five are needed, and four irredundant equations
  suffice at that width. In a second presentation just one equation
  needs a fifth variable. It removes a test already made earlier
  on the path. The two-equation proof uses 13 variables.
* More generally, choose any m ≥ 1 owners whose guarded choices are
  available. Every such algebra has a finite basis. As long as two
  or more players lack a guard, five variables still suffice. With
  one or none left the minimum jumps to **2K+2**. The [Lean
  proof](KFOL/Owner/Several/Basis.lean) builds a separating assignment
  by testing small sets of inputs. A pair of stars,
  one for each possible source of a win, witnesses the jump. The
  [finite checks](checks/algebra/guarded_width.py) illustrate why
  omitting any one input restores the missing observation. Counting
  equations separately, the minimum is m+1 with reset and max(2,m)
  without it. Removing reset leaves the variable bound unchanged.
  The [counting argument](KFOL/Equational/Rooted/Single.lean)
  works for a wider class of algebras. Combine equations with a common
  root using a binary term. For the lower bound let each operation
  return its root input with an optional bit flip. Every equation
  gives one parity condition. Idempotence forces all flips to be off.
* Recognition from explicit operation tables or explicit source probes
  is PSPACE-complete. With only complete canonical prime lists it is
  EXPSPACE-complete at every fixed K ≥ 3, even with bounded prime
  width. The latter problems take exponential space in the arity
  and admit no subexponential-space algorithm in that parameter.
  Even positive DNFs of bounded width give EXPSPACE-completeness.
  At K = 2, full tables and positive DNFs with nonempty outputs admit
  logarithmic-space tests. Positive formulas of depth three already
  give coNP-completeness.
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
| Bases | Nonfinite basis, exact variable and equation counts with and without reset, four-law and minimum two-law presentations with one owner | Finite independence witnesses, the integral determinant consequence of the counting argument |
| Table recognition | Machine-level PSPACE results for explicit inputs | Logspace refinements, the two-player classification and EXPSPACE for succinct representations |
| Tests | Full abstraction, one-pair separation, rational membership and projected predicates | Sharp numbers of active players for arbitrary relations |
| Comparison | Quadratic feasibility, projection inclusion and equality via actual deterministic rounds | Complexity bounds, binary reductions, arbitrary compact sets and flattening |
| Realization by pairs | Filtering, rational witnesses, the whole edge and rational lists paying one player throughout | Algebraic extrema, ranges and insertion, sum comparisons, finite list criteria and menu bounds |
| Curves | Reversible steps and shears, transfer equations, the three-by-three table and the cubic obstruction | Realization with two positive shares, the rational arc theorem and the full cubic construction |
| Measurement | Finite precision and lottery bounds | Sharp asymptotic costs and noisy coding |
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
   occur when every round has at most two active players. Two players
   paid throughout suffice for a full classification. What can
   happen as different shares reach zero? Which curves beyond the
   cubic can be produced using only three actions? For rational
   lists the outstanding vertex case concerns two incident edges.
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
5. **Guarded identities.** Can two identities over five variables
   suffice at once? First try to reduce how many variables are needed
   to isolate one law from a combined equation. Proving independence
   of a given list alone cannot settle this.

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
