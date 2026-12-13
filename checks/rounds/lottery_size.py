"""Exact arithmetic checks for the two lottery size propositions."""
from fractions import Fraction as F
from itertools import product
from math import ceil, gcd, lcm, prod


def stage(table):
    """Return None for a pure equilibrium, otherwise the two mixing probabilities."""
    a, b, c, d = table
    for i, j in product(range(2), repeat=2):
        cell = table[2*i+j]
        if cell[0] >= table[2*(1-i)+j][0] and cell[1] >= table[2*i+1-j][1]:
            return None
    row = (d[1]-c[1]) / (a[1]-b[1]-c[1]+d[1])
    col = (d[0]-b[0]) / (a[0]-b[0]-c[0]+d[0])
    assert 0 < row < 1 and 0 < col < 1
    return row, col


def outcome(table, row, col):
    probs = row*col, row*(1-col), (1-row)*col, (1-row)*(1-col)
    return tuple(sum(p*x for p, x in zip(probs, shares)) for shares in zip(*table))


def check_vertex(m):
    grid = [(F(i, m), F(j, m), F(m-i-j, m))
            for i in range(m+1) for j in range(m+1-i)]
    count = 0
    for table in product(grid, repeat=4):
        mix = stage(table)
        if mix is None:
            continue
        count += 1
        for w, share in enumerate(outcome(table, *mix)):
            # Minimum child costs consistent with the inductive bound.
            n = 1 + sum(ceil(1/(1-law[w]))-1 for law in table if law[w] != 1)
            assert (1-share)*(n+1) >= 1
    print(f"{len(grid)**4} tables, {count} without pure equilibria.")
    assert count > 0


def check_digits(steps):
    a, b, c = F(1, 64), F(1, 64), F(62, 64)
    nodes = 0
    for step in range(1, steps+1):
        P, Q = a.denominator, b.denominator
        Y = 2*Q-b.numerator
        divisors = {k: gcd(P+k*a.numerator, Y) for k in range(1, 5)}
        assert prod(divisors.values()) <= 12*Y
        # Prefer larger k on ties to exercise nontrivial bottom-right cells.
        k = min(divisors, key=lambda i: (divisors[i], -i))
        nodes += k
        X = P+k*a.numerator
        side = F(0), F(1), F(0)
        table = ((a, b, c), side, side, (F(1, k), F(0), 1-F(1, k)))
        x, y, z = outcome(table, *stage(table))
        assert x == a/(1+k*a) and y == 1/(2-b)
        assert x.denominator == X and y.denominator == Y
        assert z.denominator*divisors[k] >= lcm(X, Y)
        assert z.denominator**2*12 >= P**2*Q
        a, b, c = z, x, y
        assert a >= F(1, 8) and b >= F(1, 68) and c >= F(1, 2)
        if step % 4 == 0:
            print(f"Step {step}, {nodes} added simultaneous nodes,"
                  f" first denominator has {a.denominator.bit_length()} bits.")


if __name__ == "__main__":
    check_vertex(4)
    check_digits(16)
