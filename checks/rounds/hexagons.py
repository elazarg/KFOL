"""Exact checks for the three-color covering and binary hexagon tests.

The screening samples include mixed equilibria and points on the indifference
segments. The uniform estimates for all laws and all mixtures are analytic.
"""

from fractions import Fraction as F
from itertools import permutations, product
from math import comb, isqrt


def triples(total):
    for x in range(total + 1):
        for y in range(total - x + 1):
            yield x, y, total - x - y


def color(p):
    return (p[1] + 2*p[2]) % 3


def check_coloring(max_n):
    count = 0
    for n in range(1, max_n + 1):
        sizes = [0, 0, 0]
        for a in triples(n):
            sizes[color(a)] += 1
            for i, j in permutations(range(3), 2):
                if a[i] > 0:
                    b = list(a)
                    b[i] -= 1
                    b[j] += 1
                    assert color(a) != color(b)
        assert min(sizes) <= comb(n+2, 2)//3
        # In units of 1/(7n), the radius is 7. Include ties and all faces.
        for q in triples(7*n):
            colors = set()
            for x in range(max(0, q[0]//7 - 1), q[0]//7 + 2):
                for y in range(max(0, q[1]//7 - 1), q[1]//7 + 2):
                    z = n-x-y
                    if z >= 0 and max(abs(q[0]-7*x), abs(q[1]-7*y), abs(q[2]-7*z)) <= 7:
                        colors.add(color((x, y, z)))
            assert len(colors) == 3
            count += 1
    print(f"Three-color covers at {count:,} grid samples.")


def law(i, j, x, y):
    p = [1-x-y]*3
    p[i], p[j] = x, y
    assert min(p) >= 0
    return tuple(p)


def at_equilibrium(table, i, j, row, col):
    """Check best replies and compute the law at the proposed mixture."""
    a, b, c, d = table
    assert 0 <= row <= 1 and 0 <= col <= 1
    row_gain = col*(a[i]-c[i]) + (1-col)*(b[i]-d[i])
    col_gain = row*(a[j]-b[j]) + (1-row)*(c[j]-d[j])
    assert (row == 0 or row_gain >= 0) and (row == 1 or row_gain <= 0)
    assert (col == 0 or col_gain >= 0) and (col == 1 or col_gain <= 0)
    return tuple(row*(col*u+(1-col)*v)+(1-row)*(col*w+(1-col)*z)
                 for u, v, w, z in zip(*table))


def screen(q, p, h, theta, i, j):
    """Stay and leave, with the endpoints and midpoint of each tie segment."""
    low = law(i, j, p[i]-h, p[j]-h)
    high = law(i, j, p[i]-h+theta, p[j]-h+theta)
    table = q, low, low, high
    yield high
    x, y = q[i]-low[i], q[j]-low[j]
    if min(x, y) < 0:
        return
    yield q
    r, s = theta/(theta+y), theta/(theta+x)
    if (r, s) != (1, 1):
        yield at_equilibrium(table, i, j, r, s)
    if (x == 0) != (y == 0):
        yield at_equilibrium(table, i, j, (1+r)/2, (1+s)/2)


def reversal(p, q, theta):
    a, b, _ = p
    return (q, law(0, 1, a-3*theta, b+theta),
            law(0, 1, a-theta, b+3*theta), law(0, 1, a-2*theta, b+2*theta))


def passes(q, p, h, theta):
    u, v = q[0]-p[0], q[1]-p[1]
    if u <= -theta or v >= theta:
        return False
    r, s = theta/(2*theta-v), theta/(2*theta+u)
    out = at_equilibrium(reversal(p, q, theta), 0, 1, r, s)
    x = out[0]-(p[0]-3*theta/2)
    y = out[1]-(p[1]+3*theta/2)
    assert x == -theta*u/(2*(2*theta+u))
    assert y == -theta*v/(2*(2*theta-v))
    return min(x, y, -x-y) >= -(h/4+h*h/(4*theta))


def check_reversal_boundary(p, theta):
    """Check both weak response cases, including opposing unilateral ties."""
    for t in (F(0), F(1, 4), F(1, 2), F(3, 4), F(1)):
        # The row player is indifferent against the first column.
        q = law(0, 1, p[0]-theta, p[1])
        row = t/2 + F(1, 2)
        # Against column one any row mix is optimal. Keep the column optimal.
        out = at_equilibrium(reversal(p, q, theta), 0, 1, 1-row, 1)
        assert out[0] == p[0]-theta
        # The column player is indifferent against the first row.
        q = law(0, 1, p[0], p[1]+theta)
        out = at_equilibrium(reversal(p, q, theta), 0, 1, 1, row)
        assert out[1] == p[1]+theta


def check_hexagons():
    count = 0
    for k in (20, 22, 24, 28):
        n = 2**k
        h, theta = F(1, n), F(1, k)
        for p in ((F(1, 3),)*3, (4*theta, 4*theta, 1-8*theta)):
            check_reversal_boundary(p, theta)
            for a, b in product(range(-20, 21), repeat=2):
                q = law(0, 1, p[0]+a*h/8, p[1]+b*h/8)
                dist = max(abs(x-y) for x, y in zip(q, p))
                results = [passes(z, p, h, theta)
                           for y in screen(q, p, h, theta, 0, 1)
                           for z in screen(y, p, h, theta, 0, 2)]
                assert dist > h or any(results)
                assert not any(results) or dist <= h+h/isqrt(n)
                count += 1
    print(f"Screening and reversal at {count:,} rational inputs.")


if __name__ == "__main__":
    check_coloring(34)
    check_hexagons()
