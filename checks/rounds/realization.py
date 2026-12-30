"""Exact small instances of the realization constructions."""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import total_ordering
from itertools import combinations_with_replacement, product
from math import lcm, prod


# Player A is 0. In each table the target B and the checker C are distinct.
L, CLAIM, R, OFF = range(4)
WINNERS = (("AA", "AC", "AB", "AC"),
          ("AB", "AB", "BB", "AC"),
          ("CB", "AC", "AA", "AC"))


def replace(profile, i, move):
    return profile[:i] + (move,) + profile[i + 1:]


class VertexGame:
    def __init__(self, checkers):
        self.checkers = checkers
        self.targets = range(1, len(checkers) + 1)
        k = 1 + max(*checkers, *checkers.values())
        self.menus = [tuple(product(self.targets, range(3)))]
        self.bit = {}
        # A player's action combines her own column (if any) and *all* her bits.
        for i in range(1, k):
            checks = [b for b in self.targets if checkers[b] == i]
            for j, b in enumerate(checks):
                self.bit[b] = j + 1
            columns = range(4) if i in self.targets else (None,)
            self.menus.append(tuple(product(columns, *([range(2)] * len(checks)))))
        self.table = {a: self.winner(a) for a in product(*self.menus)}

    def winner(self, actions, exception=True):
        b, row = actions[0]
        c = self.checkers[b]
        col, bit = actions[b][0], actions[c][self.bit[b]]
        if exception and row == 0 and col == CLAIM:
            if any(actions[j][0] == CLAIM for j in self.targets if j != b):
                return 0
        return {"A": 0, "B": b, "C": c}[WINNERS[row][col][bit]]

    def check_switches(self):
        """Verify the pointwise effects of switching one coordinate of a joint move."""
        for actions, winner in self.table.items():
            b, row = actions[0]
            c = self.checkers[b]
            col, bit = actions[b][0], actions[c][self.bit[b]]
            if row == 0 and bit == 0:
                assert winner == 0
            for j in self.targets:
                old = actions[j][0]
                for new in (L, R):
                    move = replace(actions[j], 0, new)
                    after = self.table[replace(actions, j, move)]
                    if b == j and new == R and row == 1:
                        assert after == j
                    if old in (L, R):
                        assert b == j or after == winner
                        continue
                    gain = (after == j) - (winner == j)
                    if j == b:
                        old_pay = old == CLAIM and bit == 1 and row == 1
                        l_pay = bit == 1 and row != 0
                        r_pay = row == 1 or (bit == 1 and row == 0)
                        assert gain == (l_pay if new == L else r_pay) - old_pay
                    assert gain >= 0
                if old == OFF and row == 1:
                    move = replace(actions[j], 0, CLAIM)
                    gain = (self.table[replace(actions, j, move)] == j) - (winner == j)
                    assert gain == (b == j and bit == 1)
                # Flip the bit for table j without moving any column or other bit.
                checker = self.checkers[j]
                index = self.bit[j]
                move = replace(actions[checker], index, 0)
                other = self.table[replace(actions, checker, move)]
                if b != j:
                    assert other == winner
                elif col in (L, R):
                    assert (other == c) - (winner == c) == (row == 2 and col == L and bit == 1)

    def check_winners(self):
        """Verify each proposed equilibrium against full joint deviations."""
        for target in (0, *self.targets):
            actions = [(target, 1) if target else (1, 0)]
            for i, menu in enumerate(self.menus[1:], 1):
                column = CLAIM if target == i else OFF if target else L
                move = (column if i in self.targets else None,)
                move += (int(bool(target)),) * (len(menu[0]) - 1)
                actions.append(move)
            actions = tuple(actions)
            assert self.table[actions] == target
            for i, menu in enumerate(self.menus):
                for move in menu:
                    assert i == target or self.table[replace(actions, i, move)] != i

    def best(self, i, opponents, exception=True):
        pay = {}
        for move in self.menus[i]:
            pay[move] = 0
            for others in product(*opponents):
                actions = others[:i] + (move,) + others[i:]
                winner = self.table[actions] if exception else self.winner(actions, False)
                pay[move] += winner == i
        peak = max(pay.values())
        return {a for a in pay if pay[a] == peak}

    def check_exception(self):
        """Deleting the exception would introduce a nonvertex equilibrium."""
        profile = (((1, 1), (2, 1)), ((CLAIM, 1),), ((CLAIM, 1),))
        for i, moves in enumerate(profile):
            others = profile[:i] + profile[i + 1:]
            assert set(moves) <= self.best(i, others, False)
        assert [self.winner(a, False) for a in product(*profile)] == [1, 2]
        assert self.best(0, profile[1:]) == {(1, 0), (2, 0)}

    def check_grid(self, d):
        """All denominator-d rows on the full six by eight by eight table."""
        grids = [list(combinations_with_replacement(menu, d)) for menu in self.menus]
        best = [{opp: self.best(i, opp) for opp in product(*(grids[:i] + grids[i + 1:]))}
                for i in range(3)]
        supports = {row: set(row) for grid in grids for row in grid}
        attained = set()
        count = 0
        for x, y, z in product(*grids):
            if (supports[x] <= best[0][y, z] and supports[y] <= best[1][x, z]
                    and supports[z] <= best[2][x, y]):
                winners = {self.table[a] for a in product(x, y, z)}
                assert len(winners) == 1
                attained.update(winners)
                count += 1
        assert attained == {0, 1, 2}
        return prod(map(len, grids)), count


@total_ordering
@dataclass
class Radical:
    """a + b sqrt(2). Keep the equilibrium calculation at the root exact."""
    a: Q
    b: Q = Q(0)

    def __add__(self, other):
        if not isinstance(other, Radical):
            return Radical(self.a + other, self.b)
        return Radical(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __mul__(self, other):
        if not isinstance(other, Radical):
            return Radical(self.a * other, self.b * other)
        return Radical(self.a * other.a + 2 * self.b * other.b,
                       self.a * other.b + self.b * other.a)

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1) * other

    def __rsub__(self, other):
        return other + (-1) * self

    def __truediv__(self, other):
        if not isinstance(other, Radical):
            return Radical(self.a / other, self.b / other)
        return self * Radical(other.a, -other.b) / (other.a**2 - 2 * other.b**2)

    def __rtruediv__(self, other):
        return Radical(Q(other)) / self

    def __eq__(self, other):
        diff = self - other
        return diff.a == diff.b == 0

    def __lt__(self, other):
        diff = self - other
        return diff.a < 0 if diff.a**2 > 2 * diff.b**2 else diff.b < 0


ROOT = Radical(Q(0), Q(1))
DELTA, EPS, BETA, ETA = Q(1, 16), Q(1, 32), Q(1, 8), Q(1, 32)


def algebraic_cell(row, col, bit):
    """The algebraic lottery for q^2 - 2 with alpha = sqrt(2)/4."""
    q = 1 + bit
    p = Q(q, 4)
    if row == 3 and col == 4:
        p += BETA
    if row < 3 and col < 4:
        j, sign = divmod(col, 2)
        direction = (1 - 2 * sign) * (q * (row == j) - (row == j + 1))
        p += EPS * (direction + DELTA * (-2, 0, 1)[row])
    from_col = ETA * bit * (row == 3)
    from_row = 2 * ETA * (1 - bit) * (col == 4)
    return p - from_row, 1 - p - from_col, from_row + from_col


def check_quits(q, root_quit=Q(0)):
    normalizer = 1 + q + q * q
    v = DELTA * (q * q - 2) / normalizer
    # Coefficients of the unsigned columns. Split leftover mass symmetrically.
    b = DELTA - v
    a = q * b - v
    extra = (1 - a - b) / 4
    x = [p / normalizer for p in (1, q, q * q)]
    y = [a + extra, extra, b + extra, extra]
    assert sum(x) == sum(y) == 1 and min(x + y) >= 0
    # Both equalizers must work even if the quit equilibrium never enters the block.
    target = q / 4 + EPS * v
    block = [[sum(p * algebraic_cell(i, j, bit)[0]
                  for bit, p in enumerate((2 - q, q - 1)))
              for j in range(4)] for i in range(3)]
    assert all(sum(p * u for p, u in zip(y, row)) == target for row in block)
    assert all(sum(p * u for p, u in zip(x, col)) == target for col in zip(*block))
    if v < 0:
        r, c = Q(1), Q(0)
    elif v == 0:
        r, c = root_quit, Q(0)
    else:
        r = c = EPS * v / (BETA + EPS * v)
    profile = [
        [p * (1 - r) for p in x] + [r],
        [p * (1 - c) for p in y] + [c],
        [2 - q, q - 1],
    ]
    assert all(sum(row) == 1 and min(row) >= 0 for row in profile)
    pay = [[0] * len(row) for row in profile]
    for actions in product(range(4), range(5), range(2)):
        shares = algebraic_cell(*actions)
        assert shares[0] > 0 and shares[1] > 0 and shares[2] >= 0 and sum(shares) == 1
        for i, action in enumerate(actions):
            pay[i][action] += shares[i] * prod(profile[j][s] for j, s in enumerate(actions)
                                                if j != i)
    for i in (0, 1):
        assert all(p == 0 or value == max(pay[i]) for p, value in zip(profile[i], pay[i]))
    assert pay[2] == [2 * ETA * c, ETA * r]
    if v < 0 or root_quit:
        assert pay[2][1] > pay[2][0]
    elif v == 0:
        assert q == ROOT and max(pay[2]) == 0
        assert max(pay[0]) == ROOT / 4 and max(pay[1]) == 1 - ROOT / 4
    else:
        assert pay[2][0] > pay[2][1]


def curve_panel(x, y):
    """p_j = t/128, p_i = t^2/256. The seventh X slot is null."""
    t = sum(x[:6])
    u, v = y[0] + y[1], y[0]
    # Slots 2,3 encode tau = 8 y_2. Slot 4 encodes the intermediate s_1.
    equations = [x[r] - t * y[r] for r in range(6)]
    equations += [
        t * (8 * (y[2] + y[3]) - 1),
        128 * t * u - 64 * x[2] * y[2],
        t * v - 8 * (x[0] + x[1]) * y[2],
        v - u * t,
    ]
    inequalities = [64 * u - t, t - 8 * y[4], 8 * t * y[4] - 128 * u]
    return [0] + equations + [-f for f in equations] + inequalities


def check_curve():
    table = {}
    for X, Y in product(range(7), range(6)):
        tests = curve_panel([int(i == X) for i in range(7)],
                            [int(i == Y) for i in range(6)])
        # Ordinary shares in units of 1/128. Use lambda = 1/(128*256).
        i, j = 64 * (Y < 2), int(X != 6)
        k = 128 - i - j
        assert 0 < k <= 128
        if k == 128:
            assert max(tests) == 0
        assert all(0 <= 256 * k + f <= 256 * 128 for f in tests)
        table[X, Y] = [i, j, k] + tests

    count = 0
    grid = [Q(r, 4) for r in range(5)]
    for t, tau, w, s in product(grid, repeat=4):
        u = w**2 / 128
        for v in {u * t, u * tau}:
            y = [v, u - v, tau / 8, (1 - tau) / 8, s / 8]
            y.append(1 - sum(y))
            x = [t * p for p in y] + [1 - t]
            assert min(x + y) >= 0 and sum(x) == sum(y) == 1
            d = lcm(*(p.denominator for p in x + y))
            totals = [0] * len(table[0, 0])
            for (X, Y), entries in table.items():
                weight = int(x[X] * d) * int(y[Y] * d)
                for j, entry in enumerate(entries):
                    totals[j] += weight * entry
            p_i, p_j, p_k = (Q(a, 128 * d**2) for a in totals[:3])
            tests = [Q(a, d**2) for a in totals[3:]]
            assert tests == curve_panel(x, y)
            assert (max(tests) == 0) == ((t == u == 0) or (t == tau == w == s))
            if max(tests) == 0:
                assert p_i + p_j + p_k == 1 and p_j == t / 128 and p_i == t**2 / 256
            if t > 0 and tau == u == 0:
                # Without the two one-sided tests the unrequested edge passes.
                assert max(tests[:-2]) == 0 < max(tests[-2:])
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all assertions are checked.")
    switches = 0
    for assignment in ({1: 2}, {1: 2, 2: 1}, {1: 2, 2: 1, 3: 1}):
        game = VertexGame(assignment)
        game.check_switches()
        game.check_winners()
        switches += len(game.table)
        if len(assignment) == 2:
            game.check_exception()
            for d in (2, 3):
                size, eq = game.check_grid(d)
                print(f"Denominator {d}, {size} profiles, {eq} on-grid equilibria, all vertex laws.")
    print(f"Checked individual column and bit switches in {switches} pure profiles.")
    for r in range(17):
        check_quits(1 + Q(r, 16))
    for r in range(5):
        check_quits(ROOT, Q(r, 4))
    print("Checked the quit incentives at 17 rational parameters and exactly at sqrt(2).")
    print(f"Checked {check_curve()} profiles near the vertex.")
