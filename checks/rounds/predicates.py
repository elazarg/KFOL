"""Exact checks for the one-round semialgebraic tester, using the standard library."""
from fractions import Fraction as Q
from itertools import product
from math import lcm, prod


# Order B, observer, any remaining players, A. Only A chooses accept or test.
B, O, A = 0, 1, -1
SPARE = -1


def check_atoms():
    """A weak and a strict atom, their conjunction and their disjunction."""
    grid = [Q(i, 6) for i in range(7)]
    values = [Q(i, 6) for i in range(-6, 7)]
    for f, g in product(values, repeat=2):
        strict = [v for v in grid if 0 <= v * (f - v) <= 1]
        weak = [v for v in grid if 0 <= v * g <= 1]
        assert 0 in strict and 0 in weak
        assert any(v * w > 0 for v, w in product(strict, weak)) == (f > 0 and g >= 0)
        assert any((v + w) / 2 > 0 for v, w in product(strict, weak)) == (f > 0 or g >= 0)


def counts(rows):
    """Use a common denominator to accumulate products of action probabilities."""
    d = lcm(*(v.denominator for row in rows for v in row.values()))
    return d, [{a: int(d * v) for a, v in row.items()} for row in rows]


class Experiment:
    """Test whether the first law's O share exceeds the last law's B share."""

    def __init__(self, k, r):
        self.k, self.r = k, r
        self.marks = range(r)
        self.others = range(1, k - 1)  # all players other than A and B
        self.s = r * k
        self.t = self.s + 1
        self.w = {(h, i): self.t + 1 + h * (k - 2) + i - 1
                  for h in self.marks for i in self.others}
        self.v = [self.t + 1 + len(self.w) + h for h in self.marks]
        self.n = self.v[-1] + 1
        self.alpha = Q(1, 8 * self.n)
        self.slots = range(r, r + 2 * self.n)
        self.positive = self.slots[::2]
        self.bonus = {self.positive[j]: i for (h, i), j in self.w.items()}
        self.bonus.update({self.positive[j]: O for j in self.v})

        menus = [(*self.marks, *self.slots, SPARE) if i in (B, O)
                 else (*self.marks, SPARE) for i in range(k - 1)]
        self.cells = {}
        self.tests = {}
        self.holes = [(h,) * (k - 1) for h in self.marks]
        for actions in product(*menus):
            self.cells[actions] = self.cell(actions)
            pure = [{a: int(a == move) for a in menu} for menu, move in zip(menus, actions)]
            self.tests[actions] = tuple(self.equations(pure))
        self.bound = max(abs(f) for tests in self.tests.values() for f in tests)
        self.check_securing()

    def reference(self, b):
        """Reference shares in sixteenths."""
        shares = [4] + [0] * (self.k - 1)
        if b in self.bonus:
            shares[self.bonus[b]] = 4
        shares[A] = 16 - sum(shares)
        return shares

    def cell(self, actions):
        """Acceptance at normal actions, before filling the unanimous marks."""
        b = actions[B]
        shares = self.reference(b)
        for h in self.marks:
            if all(actions[i] == h for i in self.others):
                for i in self.others:
                    if b == self.positive[self.w[h, i]]:
                        shares[i] = 0
            if b == h and all(a == h for a in actions[O + 1:]):
                p = self.positive[h * self.k + B]
                if actions[O] in (p, p + 1):
                    shares[B] = 1 if actions[O] == p else 5
        shares[A] = 16 - sum(shares[:-1])
        return shares

    def check_securing(self):
        """Sum the unilateral guarantees in all four regions of the table."""
        m = self.bound  # use signed adjustments f / (4m)
        accept_quit = [4, 12] + [0] * (self.k - 2)
        test_quit = [12] + [0] * (self.k - 2) + [4]
        for actions, shares in self.cells.items():
            assert min(shares) >= 0 and sum(shares) == 16
            reference = self.reference(actions[B])
            spares = [self.cells[actions[:i] + (SPARE,) + actions[i + 1:]][i]
                      for i in self.others]
            guard = [accept_quit[B]] + spares + [reference[A]]
            assert guard == reference and sum(guard) == 16
            change = 4 * max(map(abs, self.tests[actions]))
            assert 0 <= reference[A] * m - change <= reference[A] * m + change <= 16 * m
            # Against testing B secures 3/4, sufficient even ignoring O's spare.
            assert reference[A] + test_quit[B] > 16
        # On a quit, A's securing test pays 1/4 for either sign.
        assert sum(accept_quit) == sum(test_quit) == 16
        assert test_quit[A] + sum(accept_quit[:-1]) > 16
        assert test_quit[A] > accept_quit[A] and test_quit[O] == 0

    def equations(self, rows):
        x, y = rows[B], rows[O]
        size = 2 * self.n
        yield from (x[a] - y[a] for a in self.slots)
        for row in (x, y):
            yield from (size * (row[p] + row[p + 1]) - 1 for p in self.positive)
        left, right = ([size * row[p] for p in self.positive] for row in (x, y))
        for h in self.marks:
            yield 4 * x[h] - y[self.positive[self.s]]
            yield sum(left[h * self.k:(h + 1) * self.k]) - 1
            for i in self.others:
                yield 8 * self.n * rows[i][h] - 1
                yield left[self.w[h, i]] - left[self.s] * right[h * self.k + i]
            yield left[self.v[h]] - left[self.s] * (1 - right[h * self.k + O])
        # s (z_1O - z_rB - s) = t, using opposite players for products.
        yield left[self.s] * (right[O] - right[(self.r - 1) * self.k + B]
                              - right[self.s]) - left[self.t]

    def encode(self, labels, s, t):
        z = sum(labels, ()) + (s, t)
        z += tuple(s * labels[h][i] for h, i in self.w)
        z += tuple(s * (1 - law[O]) for law in labels)
        rows = []
        for i in range(self.k - 1):
            row = dict.fromkeys(self.marks, self.alpha * (s if i == B else 1))
            if i in (B, O):
                for p, v in zip(self.positive, z):
                    row[p] = Q(v, 2 * self.n)
                    row[p + 1] = Q(1 - v, 2 * self.n)
            row[SPARE] = 1 - sum(row.values())
            assert row[SPARE] > 0 and min(row.values()) >= 0
            rows.append(row)
        return rows

    def residuals(self, rows):
        """Integrate each test on the pure table and compare with its mixed formula."""
        d, weights = counts(rows)
        residuals = [0] * len(next(iter(self.tests.values())))
        for actions, tests in self.tests.items():
            mass = prod(row[a] for row, a in zip(weights, actions))
            for j, f in enumerate(tests):
                residuals[j] += mass * f
        actual = [Q(f, d**len(rows)) for f in residuals]
        assert actual == list(self.equations(rows))
        return actual

    def check(self, laws, labels, s, t):
        """Compute all unilateral payoffs, including off-support actions."""
        rows = self.encode(labels, s, t)
        d, weights = counts(rows)
        refs = [sum(p * self.reference(a)[i] for a, p in rows[B].items()) / 16
                for i in range(self.k)]
        assert refs[O] == self.r * self.alpha * s
        assert all(min(law) >= 0 and sum(law) == 1 for law in laws)
        table = self.cells.copy()
        table.update((a, [16 * q for q in law]) for a, law in zip(self.holes, laws))
        deviations = [dict.fromkeys(row, 0) for row in rows]
        for actions, shares in table.items():
            w = [row[a] for row, a in zip(weights, actions)]
            for i, a in enumerate(actions):
                deviations[i][a] += shares[i] * prod(w[:i] + w[i + 1:])
        outcome = []
        for i, pay in enumerate(deviations):
            for a in pay:
                pay[a] = Q(pay[a], 16 * d**(self.k - 2))
                gain = 0
                if a in self.marks:
                    gain = (laws[a][i] - labels[a][i]) * self.alpha**(self.k - 2)
                    if i != B:
                        gain *= s
                assert pay[a] == refs[i] + gain
            outcome.append(sum(p * pay[a] for a, p in rows[i].items()))
        outcome.append(1 - sum(outcome))
        best = all(max(pay.values()) <= outcome[i] for i, pay in enumerate(deviations))
        assert deviations[B][SPARE] == Q(1, 4)  # B can also quit
        residuals = self.residuals(rows)
        best_test = refs[A] + max(map(abs, residuals)) / (4 * self.bound)
        equilibrium = best and best_test <= outcome[A]
        if equilibrium:
            assert outcome == refs
        return equilibrium, outcome[O], residuals


def check_experiment(k, r):
    game = Experiment(k, r)
    first = tuple(Q(1, 2 * k) + Q(i == O, 2) for i in range(k))
    last = tuple(Q(i == k - 1) for i in range(k))
    laws = (first, last)[:r]
    diff = first[O] - laws[-1][B]
    s = diff / 2
    for witness in (s, diff, Q(0)):
        ok, share, _ = game.check(laws, laws, witness, witness * (diff - witness))
        assert ok and share == r * game.alpha * witness

    # With honest labels a slack error in either direction must be detected.
    for sign in (-1, 1):
        ok, _, tests = game.check(laws, laws, s, s * s - sign * s * s)
        assert not ok and tests[-1] == sign * s * s and not any(tests[:-1])
    # Keep a valid certificate but replace one hole by a point law.
    point = tuple(Q(i == B) for i in range(k))
    for h in range(r):
        changed = laws[:h] + (point,) + laws[h + 1:]
        ok, _, tests = game.check(changed, laws, s, s * s)
        assert not ok and not any(tests)
    # The last substitution falsifies the strict comparison. With accurate
    # labels the observer can obtain zero, but any positive witness fails.
    false_laws = laws[:-1] + (point,)
    ok, share, _ = game.check(false_laws, false_laws, Q(0), Q(0))
    assert ok and share == 0
    ok, _, tests = game.check(false_laws, false_laws, s, Q(0))
    assert not ok and tests[-1] < 0

    # Corrupt one announcement at a time, without changing the other players.
    for i in range(k - 1):
        rows = game.encode(laws, s, s * s)
        transfer = rows[i][0] / 2
        rows[i][SPARE] += transfer
        rows[i][0] -= transfer
        assert min(game.residuals(rows)) < 0
    rows = game.encode(laws, s, s * s)
    p = game.positive[O]
    rows[O][p], rows[O][p + 1] = rows[O][p + 1], rows[O][p]
    tests = game.residuals(rows)
    assert min(tests) < 0 < max(tests)
    for var in (game.w[0, O], game.v[0]):
        rows = game.encode(laws, s, s * s)
        p = game.positive[var]
        for i in (B, O):
            rows[i][p], rows[i][p + 1] = rows[i][p + 1], rows[i][p]
        failures = [f for f in game.residuals(rows) if f != 0]
        assert len(failures) == 1 and failures[0] > 0
    return len(game.cells)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all assertions are checked.")
    check_atoms()
    for k, r in product((3, 4), (1, 2)):
        cells = check_experiment(k, r)
        print(f"K = {k}, r = {r}, checked deviations over {cells} normal cells.")
