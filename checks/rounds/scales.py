"""Exact checks for the growth of the set of forced interior laws.

Check a balanced example of the auxiliary square, both unit responses,
a full inverse column and its propagation through single links. The
last calculation uses formal infinitesimal gaps. All targets start at
the row sums of the matrix, whose positive solution is the all-ones
vector. The selected pairs have equal row sums, so any sufficiently
small perturbation, in any of the tested orders, still gives a positive
solution. Only the rational coefficients of the perturbations are needed.
"""

from fractions import Fraction as F
from random import Random


def order_two(x):
    """Exponent of 2 in a nonzero rational."""
    assert x

    def lowbit(n):
        return (n & -n).bit_length() - 1

    return lowbit(x.numerator) - lowbit(x.denominator)


def full_rank(rows):
    """Elimination in a small prime field suffices to prove full rank over Q."""
    p = 1009
    a = [row[:] for row in rows]
    for j in range(len(a)):
        i = next(i for i in range(j, len(a)) if a[i][j])
        a[j], a[i] = a[i], a[j]
        inv = pow(a[j][j], -1, p)
        for i in range(j+1, len(a)):
            if a[i][j]:
                c = a[i][j] * inv % p
                a[i] = [(v - c*w) % p for v, w in zip(a[i], a[j])]


def digits(q):
    """Balanced, equal-weight rows. Same-level exchanges and one split per level."""
    p = 8*q
    rng = Random(530)
    rows = [[] for _ in range(p)]
    for _ in range(q):
        # Use each of the eight cyclic shifts equally often.
        shifts = list(range(8))*q
        rng.shuffle(shifts)
        for row, t in zip(rows, shifts):
            row.extend(int((j-t) % 8 in (0, 1, 2, 4)) for j in range(8))
    unused = rows.copy()
    for j in range(0, p-8, 8):
        upper = next(row for row in unused if row[j] and not any(row[j+8:j+10]))
        lower = next(row for row in unused if not row[j] and all(row[j+8:j+10]))
        unused.remove(upper)
        unused.remove(lower)
        for k in (j, j+8, j+9):
            upper[k], lower[k] = lower[k], upper[k]

    weights = [F(1, 2**(j//8+1)) for j in range(p)]
    assert all(sum(col) == p//2 for col in zip(*rows))
    assert all(2*sum(w for b, w in zip(row, weights) if b) == sum(weights)
               for row in rows)
    full_rank(rows)
    return rows, weights


# Index 31-vectors by the nonzero bit strings in five coordinates.
points = range(1, 32)
neighbors = [[j-1 for j in points if (i & j).bit_count() % 2 == 0]
             for i in points]
permutation = [(i ^ 3 if i % 4 in (1, 2) else i) - 1 for i in points]


def incidence(v):
    return [sum(v[j] for j in row) for row in neighbors]


def swap(v):
    return [v[j] for j in permutation]


def check_incidence():
    for i in points:
        e = [int(i == j) for j in points]
        assert incidence(incidence(e)) == [8*x + 7 for x in e]
        assert swap(incidence(e)) == incidence(swap(e))


def action(rows, vec, transpose=False):
    """Apply the actual zero-one matrix L or its transpose, in 31-entry groups.

    D and E both repeat the same auxiliary row on the two groups of each pair.
    In particular 31 E^t K^{-1} D = (31/15) rows^t rows is nonsingular.
    """
    groups, aux = vec
    sums = [sum(a)+sum(b) for a, b in groups]
    extras = [sum(t for t, d in zip(sums, col) if d) for col in zip(*rows)]
    result = []
    zero = [0]*31
    for t, (a, b) in enumerate(groups):
        h = sum(x for x, d in zip(aux, rows[t]) if d)
        pa, pb = incidence(a), incidence(b)
        if transpose:
            prev_a, prev_b = groups[t-1] if t else (zero, zero)
            left = [x+y+h for x, y in zip(pa, pb)]
            right = [x+y+z+h for x, y, z in zip(pb, prev_a, swap(prev_b))]
        else:
            nxt = groups[t+1][1] if t+1 < len(groups) else zero
            left = [x+y+h for x, y in zip(pa, nxt)]
            right = [x+y+z+h for x, y, z in zip(pa, pb, swap(nxt))]
        result.extend(left+right)
    return result + extras


def responses():
    n = q = 12
    p = 8*q
    N = 16*n
    assert 2**(2*q-2) < N**3 <= 2**(2*q)
    rows, weights = digits(q)
    size = 31*N + p
    gamma = F(4, 31*N)
    aux = [2*(1-15*gamma)*w/sum(weights) for w in weights]
    direct = [([gamma]*31, [0]*31)]*p
    dual = [([0]*31, [gamma]*31)] + [([gamma/15]*31, [14*gamma/15]*31)]*(p-1)
    assert action(rows, (direct, aux)) == [1]*size
    assert action(rows, (dual, aux), True) == [1]*size
    total = 31*p*gamma + sum(aux)
    assert 3 < total < 4

    # The column of the transposed inverse at coordinate 1 in B_1.
    e = [int(i == 1) for i in points]
    b = [F(x, 8) - F(7, 120) for x in incidence(e)]
    column = []
    for _ in range(p):
        column.append(([-v for v in b], b))
        b = [x/8 for x in incidence([s-t for s, t in zip(b, swap(b))])]
    impulse = [0]*size
    impulse[31] = 1
    assert action(rows, (column, [0]*p), True) == impulse
    assert max(abs(x) for a, b in column for x in b) <= F(1, 8)
    for j in range(1, 3*n+1):
        _, b = column[2*j]
        assert b[1] == -b[0] == F(1, 2**(j+4))
    print(f"Matrix of order {size}: checked both unit responses and {3*n} powers.")
    return n, gamma, total, dual, column


def check_transmission():
    n, gamma, total, dual, col = responses()

    def run(lengths):
        # The first link starts in B_1. Links land in B_1 until the
        # final copy, where they land in A_1 to read a nonzero mass.
        read = dual[0][1][0]
        effects = []
        for length in lengths:
            effects.append([])
            for k in range(1, 4):
                w, h = dual[2*k][1], col[2*k][1]
                # These two rows have equal sums prior to perturbation.
                changes = (w[1]-read*h[1]) - (w[0]-read*h[0])
                assert changes == -read / 2**(k+3)
                effects[-1].append(changes)
            new = dual[2*length][1][1] - read*col[2*length][1][1]
            assert order_two(new) == order_two(read) - length - 4
            read = new

        # The intermediate columns have sum zero, the last has sum gamma.
        beta = (len(lengths)+2)*total - read*gamma
        assert order_two(beta) == order_two(read) + order_two(gamma)
        return beta, effects

    def effects(z):
        lengths = [2*n + int(t*z) - int((t-1)*z) for t in range(1, 5)]
        # List the last run first. Within each run the links go forward.
        beta, second = run(lengths[:2])
        _, first = run(lengths[2:])
        return second + [[-beta*x for x in group] for group in first]

    # Deliberately choose gaps so all four copies collide for equal lengths.
    gaps = [F(2)**(-order_two(g[0])) for g in effects(0)]

    def changes(z):
        return [gap*x for gap, group in zip(gaps, effects(z)) for x in group]

    assert len(set(map(order_two, changes(0)))) == 3
    deltas = changes(F(7, 2))
    assert len(set(map(order_two, deltas))) == 12
    sums = {0}
    for delta in deltas:
        sums |= {t+delta for t in sums}
    assert len(sums) == 2**12
    print(f"Two runs: 3 initial exponents, 12 after moving links, {len(sums)} sums.")


if __name__ == "__main__":
    check_incidence()
    check_transmission()
