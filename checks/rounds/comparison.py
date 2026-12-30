"""Exact finite checks for the challenge table and its single-winner compiler."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product

from finite_laws import finite_table


I, J, K = range(3)
FIRST, SECOND = -1, -2


def check_bits():
    """Coefficient reduction, including leading zeros in the padded expansion."""
    for width in range(1, 9):
        for c, w in product(range(2**width), (Q(0), Q(1, 3), Q(1))):
            u = Q(0)
            for j in range(width):
                bit = (c >> j) & 1
                u = (u + bit * w) / 2
                assert 0 <= u <= 1
            assert u == c * w / 2**width


def average(table, weights):
    """Unnormalized vector expectation using integer multiplicities."""
    out = [0] * len(next(iter(table.values())))
    for cell, w in weights.items():
        for j, x in enumerate(table[cell]):
            out[j] += w * x
    return out


class Challenge:
    """First m of n coordinates visible, with 2 z_1 z_n - z_1^2 + z_2 = 1."""

    def __init__(self, n, m):
        self.n, self.m = n, m
        self.extra = m > 2
        self.slots = range(0 if self.extra else 1, 2 * n + 1)
        self.positive = range(1, 2 * n + 1, 2)
        self.passive = {self.positive[j]: j + 1 for j in range(2, m)}
        self.monomials, self.tests = {}, {}
        vertices = {s: [int(a == s) for a in range(2 * n + 1)] for s in self.slots}
        for X, Y in product(self.slots, repeat=2):
            monomials, tests = self.panel(vertices[X], vertices[Y])
            if Y == 0 and X != 0:
                assert not any(monomials) and not any(tests)
            self.monomials[X, Y] = monomials
            self.tests[X, Y] = tests
        self.M = max(abs(f) for entries in self.tests.values() for f in entries)
        self.D = 8 * self.M
        self.accept, self.gains = {}, {}
        self.check_cells()

    def panel(self, x, y):
        n = self.n
        if self.extra:
            tests = [x[0] * (2 * y[0] - 1)]
            tests.extend(2 * (1 - y[0]) * x[s] - y[s] for s in range(1, 2 * n + 1))
            tests.extend((1 - y[0]) * (2 * n * (x[p] + x[p + 1]) - 1)
                         for p in self.positive)
            constant = 2 * (1 - y[0])
            linear = [2 * n * y[p] for p in self.positive]
            factor = 4 * n * n
        else:
            tests = [x[s] - y[s] for s in self.slots]
            tests.extend(n * (x[p] + x[p + 1]) - 1 for p in self.positive)
            constant = 1
            linear = [n * x[p] for p in self.positive]
            factor = n * n
        quadratic = [factor * x[p] * y[q] for p, q in product(self.positive, repeat=2)]
        tests.append(2 * quadratic[n - 1] - quadratic[0] + linear[1] - constant)
        return [constant] + linear + quadratic, tests

    def cell(self, X, Y, adjustment=None):
        """Shares in units of 1/D. A zero adjustment still means testing."""
        M, D = self.M, self.D
        zeros = [0] * len(self.passive)
        b = M * ((4 * (X == 0) if self.extra else 2) + (X == 3))
        if Y in (FIRST, SECOND):
            if adjustment is not None:
                return [0, 4 * M, 4 * M] + zeros
            quit_share = b if Y == FIRST else 2 * M
            return [D - quit_share, quit_share, 0] + zeros
        a = M * ((int(Y != 0) if self.extra else 2) + (Y == 1))
        c = D - a - b
        if Y == 0 and X in self.passive:
            assert a == b == 0 and not any(self.tests[X, Y])
            return [D * (j == self.passive[X]) for j in range(self.m + 1)]
        if adjustment is None:
            return [a, b, c] + zeros
        h = c + adjustment
        return [D - h, 0, h] + zeros

    def check_cells(self):
        """Check the two strict deviation arguments, including both quits."""
        for X, Y in product(self.slots, (*self.slots, FIRST, SECOND)):
            accept = self.cell(X, Y)
            assert min(accept) >= 0 and sum(accept) == self.D
            quit_move = Y in (FIRST, SECOND)
            if not quit_move:
                assert accept[I] == self.cell(self.slots[0], Y)[I]
                assert accept[J] == self.cell(X, FIRST)[J]
                self.accept[X, Y] = accept
            elif Y == SECOND:
                assert 4 * accept[J] == self.D
            changes = []
            for f in self.tests.get((X, Y), (0,)):
                plus, minus = self.cell(X, Y, f), self.cell(X, Y, -f)
                for test in (plus, minus):
                    assert min(test) >= 0 and sum(test) == self.D
                    if quit_move:
                        assert test == [0, self.D // 2, self.D // 2] + [0] * len(self.passive)
                    else:
                        assert test[J] < self.cell(X, FIRST, 0)[J]
                assert plus[K] + minus[K] - 2 * accept[K] == self.D * quit_move
                if not quit_move:
                    assert plus[K] - accept[K] == accept[K] - minus[K] == f
                    changes.append(plus[K] - accept[K])
            if not quit_move:
                self.gains[X, Y] = changes

    def check_mixture(self, x, y, z=None):
        """x and y are integer weights of equal total mass. Check all signed gains."""
        d = sum(x)
        assert sum(y) == d
        weights = {(a, b): x[a] * y[b] for a, b in product(self.slots, repeat=2)
                   if x[a] and y[b]}
        pay = average(self.accept, weights)
        gains = average(self.gains, weights)
        assert sum(pay) == self.D * d**2
        # Each of the pure test tables must independently interpolate its
        # formula on mixed rows, even far from a valid encoding.
        _, mixed = self.panel([Q(v, d) for v in x], [Q(v, d) for v in y])
        assert gains == [v * d**2 for v in mixed]
        j_stays = 4 * pay[J] >= self.D * d**2
        passes = not any(gains) and j_stays
        encoded = (x == y and x[0] * 2 == d * self.extra
                   and all(self.n * (x[p] + x[p + 1]) == d - x[0] for p in self.positive))
        spurious = self.extra and x[0] == 0 and y[0] == d
        assert (not any(gains[:-1])) == (encoded or spurious)
        if spurious:
            assert not any(gains) and not j_stays
        if not encoded:
            assert not passes and z is None
            return

        decoded = [Q(self.n * x[p], d - x[0]) for p in self.positive]
        assert z is None or z == decoded
        z = decoded
        target = [1] + z + [a * b for a, b in product(z, repeat=2)]
        assert average(self.monomials, weights) == [d**2 * v for v in target]
        f = 2 * z[0] * z[-1] - z[0]**2 + z[1] - 1
        assert gains[-1] == d**2 * f and passes == (f == 0)
        if self.extra:
            a = Q(1, 16) + z[0] / (16 * self.n)
            b = Q(1, 4) + z[1] / (16 * self.n)
        else:
            a, b = (Q(1, 4) + t / (8 * self.n) for t in z[:2])
        passive = [t / (4 * self.n) for t in z[2:self.m]]
        target = [a, b, 1 - a - b - sum(passive)] + passive
        assert pay == [self.D * d**2 * t for t in target]
        return (f > 0) - (f < 0)

    def check_grid(self):
        signs = set()
        for digits in product(range(4), repeat=self.n):
            x = [3 * self.n * self.extra]
            for t in digits:
                x.extend([t, 3 - t])
            signs.add(self.check_mixture(x, x, [Q(t, 3) for t in digits]))
        assert signs == {-1, 0, 1}
        rows = [[pair.count(a) for a in range(2 * self.n + 1)]
                for pair in combinations_with_replacement(self.slots, 2)]
        for x, y in product(rows, repeat=2):
            self.check_mixture(x, y)
        return 4**self.n, len(rows)**2


def check_residues(h, lists):
    """Two base actions per active player. Winner h is passive."""
    d = len(lists[0])
    actions = tuple(product(range(2), range(d)))
    base = dict(zip(product(range(2), repeat=h), lists))
    winners = {}
    for moves in product(actions, repeat=h):
        cells, residues = zip(*moves)
        row = base[cells]
        winner = row[sum(residues) % d]
        assert (winner == h) == (h in row)
        winners[moves] = winner

    # Equal mixtures of two arbitrary (action, residue) pairs, plus the uniform
    # lifts of pure and fair binary actions. Residues can depend on base actions.
    lifts = {tuple(product(row, range(d))) for row in ((0,), (1,), (0, 1))}
    rows = sorted(set(combinations_with_replacement(actions, 2)) | lifts)
    response = {}
    for i in range(h):
        for opponents in product(rows, repeat=h - 1):
            original = [0, 0]
            expanded = dict.fromkeys(actions, 0)
            for moves in product(*opponents):
                cells = tuple(a for a, r in moves)
                for a in range(2):
                    original[a] += base[cells[:i] + (a,) + cells[i:]].count(i)
                for m in actions:
                    expanded[m] += winners[moves[:i] + (m,) + moves[i:]] == i
            # A fresh uniform residue preserves every base deviation.
            for a in range(2):
                assert sum(expanded[a, r] for r in range(d)) == original[a]
            if any(row in lifts for row in opponents):
                assert all(d * expanded[a, r] == original[a] for a, r in actions)
            response[i, opponents] = original, expanded

    equilibria = correlated = 0
    for profile in product(rows, repeat=h):
        old, new = [], []
        original_ne = expanded_ne = True
        for i, row in enumerate(profile):
            original, expanded = response[i, profile[:i] + profile[i + 1:]]
            old.append(sum(original[a] for a, r in row))
            new.append(d * sum(expanded[m] for m in row))
            original_ne &= old[i] == len(row) * max(original)
            expanded_ne &= new[i] == d * len(row) * max(expanded.values())
        assert sum(old) == sum(new)  # passive awards cannot change
        if all(row in lifts for row in profile):
            assert old == new and original_ne == expanded_ne
        if expanded_ne:
            assert old == new and original_ne
            equilibria += 1
            # Two distinct base actions, each tied to a different residue.
            if any(len(row) == 2 and row[0][0] != row[1][0] and row[0][1] != row[1][1]
                   for row in profile):
                correlated += 1
    assert 0 < equilibria < len(rows)**h
    return len(rows)**h, equilibria, correlated


def check_passive_exception():
    """A half share to a passive player can disappear at equilibrium."""
    winners = (0, 2)  # active players 0 and 1, passive player 2
    assert winners.count(0) == 1 and winners[0] == 0
    for player in (0, 1):
        for residue in (0, 1):
            assert (winners[residue] == player) <= (winners[0] == player)


def check_binary_sums():
    """Enumerate equilibria for the digit update, allowed weights and sum targets."""
    quarter, eighth, q = Q(1, 4), Q(1, 8), Q(3, 8)
    c, only_b = (quarter, q, q), (Q(0), Q(1), Q(0))

    def law(a, b):
        assert min(a, b, 1-a-b) >= 0
        return a, b, 1-a-b

    def digits(sigma, beta, base, w, denom):
        assert 0 <= w < denom and denom & (denom - 1) == 0
        current = law(sigma + Q(1, base), beta)
        for j in range(denom.bit_length()-1):
            e = base + ((w >> j) & 1)
            result = finite_table((current, law(sigma + Q(1, e), 3*beta/2)),
                                  (law(sigma, beta), law(sigma + Q(2, e), beta/2)))
            assert len(result) == 1
            current, = result
        assert current == law(sigma + 1/(base + Q(w, denom)), beta)
        return current

    def keep(role, old, alt):
        # Tested only for the existence of a successful pure choice.
        return old if old[role] >= alt[role] else alt

    digit_cases = sums = filters = 0
    for denom in (1, 2, 4, 8, 16, 32, 64):
        weights = [digits(quarter, quarter, 8, w, denom) for w in range(denom)]
        digit_cases += denom
        for w, left in enumerate(weights):
            right = weights[0]
            if w:
                assert finite_table((left, right), (only_b, right), I, K) == {left, right}
            y = weights[(5*w+2) % denom]
            total = w + (5*w+2) % denom
            law_set = finite_table((left, c), (c, y))
            assert law_set == {law(quarter + 1/(16 + Q(total, denom)), Q(5, 16))}
            sums += 1
        for n in (2, 4, 8, 16):
            p = q - eighth/n
            for t in range(denom):
                first = digits(quarter, eighth, 8*n, t, denom)
                second = digits(p+eighth, eighth, 8*n, t, denom)
                digit_cases += 2
                target = law(quarter+1/(8*n + Q(t, denom)), p)
                assert first[I] == target[I] and second[K] == target[K]
                for w in {t, 0, denom-1, t+1}:
                    x = law(quarter + 1/(8*n + Q(w, denom)), p)
                    # At equality it is possible to keep the term at both gates.
                    # Otherwise a strict preference at one gate discards it.
                    candidate = keep(K, keep(I, x, first), second)
                    out = keep(J, candidate, law(Q(3, 4), quarter))
                    assert (out[K] > 0) == (w == t)
                    both = finite_table((x, only_b), (only_b, target), I, K)
                    rival = law(quarter, 3*quarter)
                    assert {keep(I, z, rival) for z in both} == {x, target, rival}
                    assert all(z[I] != quarter for z in both)
                    filters += 1
    print(f"Checked {digit_cases} digit strings, {sums} sums, {filters} target and union tests.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all assertions are checked.")
    check_bits()
    check_binary_sums()
    grid = mixtures = 0
    for n in (2, 3, 4):
        for m in range(2, n + 1):
            g, p = Challenge(n, m).check_grid()
            grid += g
            mixtures += p
    print(f"Checked {grid} encoded points and {mixtures} pairs of half-integral slot rows.")
    check_passive_exception()
    games = [
        (2, [(0, 1), (0, 0), (1, 1), (2, 2)]),
        (3, [(0, 1, 2), (0, 0, 1), (0, 2, 2), (1, 2, 2),
             (1, 1, 2), (0, 2, 0), (0, 1, 1), (3, 3, 3)]),
    ]
    for h, lists in games:
        profiles, eq, dependent = check_residues(h, lists)
        print(f"{h} active players, {profiles} residue profiles checked, "
              f"{eq} on-grid equilibria ({dependent} with action-dependent residues).")
