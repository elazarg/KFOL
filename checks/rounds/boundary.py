"""Construct rational three-player lists and check the menu hierarchy.

The boundary cases use integer triples with a common total, divisible
by three for the auxiliary low offer. The last check verifies a family
of larger menus by enumerating mixed equilibria with exact fractions.
"""

from fractions import Fraction as F
from itertools import combinations, product

from finite_laws import (finite_rectangle, finite_table, grid, join,
                         one_or_two, positive_coordinate, public)


def with_base(laws, i):
    """Public choice with a common lowest alternative and no ties above it."""
    base = min(laws, key=lambda p: p[i])
    result = {base}
    for p in laws:
        if p != base:
            result = public(i, result, one_or_two([p, base]))
    return result


def extend_level(level, q, i):
    """All members of the level pay i equally. The exception q pays i zero."""
    values = level + [q]
    j, k = [s for s in range(3) if s != i]
    for r in (j, k):
        if len({p[r] for p in values}) == len(values):
            return with_base(values, r)
    for r, s in ((j, k), (k, j)):
        tied = next(p for p in level if p[r] == q[r])
        if tied[s]:
            assert min(tied[r], q[s]) > 0
            rest = [p for p in level if p != tied]
            base = min(rest, key=lambda p: p[r])
            assert base[r] < q[r]
            pair = join(r, s, one_or_two([q, tied]), {base})
            return public(r, with_base(rest, r), pair)
    raise AssertionError("The two ties are the endpoints at one half")


def one_zero(laws, i):
    exceptions = [p for p in laws if p[i] == 0]
    if not exceptions:
        return positive_coordinate(i, laws)
    (q,) = exceptions
    result = {q}
    for height in {p[i] for p in laws} - {0}:
        group = [p for p in laws if p[i] == height]
        result = public(i, result, extend_level(group, q, i))
    return result


def boundary(laws):
    """Return a checked construction or None for a forbidden list."""
    total = sum(laws[0])
    assert all(sum(p) == total and min(p) == 0 for p in laws)
    vertices = [p for p in laws if max(p) == total]
    mids = [p for p in laws if 2*max(p) == total]
    if len(vertices) > 1 or len(mids) == 3:
        return None
    for i in range(3):
        if sum(p[i] == 0 for p in laws) <= 1:
            return one_zero(laws, i)
    if not vertices:
        return None

    (vertex,) = vertices
    k = vertex.index(total)
    i, j = [s for s in range(3) if s != k]
    left = [p for p in laws if p[i] and not p[j]]
    right = [q for q in laws if q[j] and not q[i]]
    if len(left) != 1 or len(right) != 1:
        return None
    (p,), (q,) = left, right
    edge = [z for z in laws if z[k] == 0]
    if any(z[i] == p[i] or z[j] == q[j] for z in edge):
        return None
    middle = [z for z in edge if z[i] > p[i] and z[j] > q[j]]
    if not middle:
        return None
    if any(z[j] < q[j] for z in edge):
        i, j, p, q = j, i, q, p
    if any(z[j] < q[j] for z in edge):
        return None
    small = [z for z in edge if z[i] < p[i]]
    ul = positive_coordinate(k, [vertex, p, q])
    ll = positive_coordinate(j, [q] + small)
    lr = positive_coordinate(i, middle)
    result = set()
    for a, b, z in product(ul, ll, lr):
        result.update(finite_table((a, p), (b, z), i, j))
    return result


def check_boundary():
    for d in (3, 4, 5):
        pts = [tuple(3*x for x in p) for p in grid(3, d) if min(p) == 0]
        good = 0
        for n in range(1, len(pts)+1):
            for laws in combinations(pts, n):
                result = boundary(laws)
                if result is not None:
                    assert result == set(laws)
                    good += 1
                elif n <= 4:
                    assert (sum(max(p) == 3*d for p in laws) > 1
                            or sum(2*max(p) == 3*d for p in laws) == 3)
        print(f"Boundary denominator {d}: {good} constructed out of {2**len(pts)-1} lists.")


def check_levels():
    count = 0
    for d in range(2, 9):
        points = [tuple(3*x for x in p) for p in grid(3, d)]
        for t in range(1, d+1):
            block = [p for p in points if p[0] == 3*t]
            for q in points:
                if q[0] or (t == d and max(q) == 3*d):
                    continue
                for n in range(1, len(block)+1):
                    for level in combinations(block, n):
                        if sum(2*max(p) == 3*d and not min(p) for p in (*level, q)) == 3:
                            continue
                        assert extend_level(list(level), q, 0) == set(level) | {q}
                        count += 1
    print(f"Checked {count} positive levels with an additional zero.")


def check_menus(m):
    if m == 2:
        rates = [F(1, 5), F(1, 6)]
        first = [F(2, 5), F(3, 5)]
    elif m == 3:
        rates = [F(1, 5), F(1, 151), F(1, 151**2)]
        first = [F(x, 11) for x in (4, 5, 6)]
    else:
        raise ValueError("Example size must be 2 or 3")
    p = [(t, 0) for t in rates]
    q = [(0, t) for t in rates]
    z = [(x, 1-x) for x in first]
    cells = [(a, b) for a in p for b in q]
    cells[0] += tuple(z)
    seen = set()
    count = 0
    for entries in product(*cells):
        table = [entries[i:i+m] for i in range(0, m*m, m)]
        seen.update(finite_rectangle(table).values())
        count += 1
    boundary_points = {(x, y) for x, y in seen if x*y*(1-x-y) == 0}
    assert boundary_points == set(p + q + z)
    harmonic = {x*y/(x+y) for x, y in combinations(rates, 2)}
    assert set(product(harmonic, repeat=2)) <= seen
    assert len(harmonic) >= 2*m-3
    interior = len(seen - boundary_points)
    if m == 2:
        assert interior == 1
    print(f"{m}x{m}: {count} tables, {3*m} boundary laws, {interior} interior.")


def inverse_blocks(rhs, transpose=False):
    """Solve the block triangular system with diagonal J-I and link e1 e2'."""
    assert len(rhs) % 3 == 0
    starts = list(range(0, len(rhs), 3))
    out = [F(0)] * len(rhs)
    source, target = (1, 0) if transpose else (0, 1)
    carry = F(0)
    for a in starts if transpose else reversed(starts):
        block = list(rhs[a:a+3])
        block[source] -= carry
        out[a:a+3] = [sum(block)/2 - x for x in block]
        carry = out[a+target]
    return out


def check_interiors():
    """Verify positive solutions and distinct values in each lower bound."""
    k = 6
    n = 6*k
    near = [F(1) + F(i, 100*k*n) for i in range(n)]
    mat = [[int((i//3 == j//3 and i != j) or (i % 3 == 0 and j == i+4))
            for j in range(n)] for i in range(n)]
    w = inverse_blocks([F(1)]*n, transpose=True)
    v = near[::-1]
    total = sum(inverse_blocks(v, transpose=True)) / (sum(w)-1)
    x = inverse_blocks([total-t for t in v], transpose=True)
    assert min(x) > 0 and sum(x) == total
    assert [sum((1-a)*p for a, p in zip(col, x))
            for col in zip(*mat)] == v

    sums = set()
    for swaps in product((0, 1), repeat=k):
        u = near.copy()
        for j, swap in enumerate(swaps):
            if swap:
                a = 6*j
                u[a], u[a+3] = u[a+3], u[a]
        y = inverse_blocks(u)
        assert min(y) > 0
        assert [sum(a*p for a, p in zip(row, y)) for row in mat] == u
        assert sum(y) == sum(p*q for p, q in zip(w, u))
        sums.add(sum(y))
    assert len(sums) == 2**k
    print(f"Two narrow intervals: {len(sums)} different first shares on {n} rows.")

    k = 4
    n = 2*k
    separated = [9**(i+1) for i in range(2*n)]
    block, alone = set(), set()
    for u in product(*zip(separated[::2], separated[1::2])):
        y = []
        for i in range(0, n, 2):
            previous = sum(y)
            y.extend([u[i]-previous, u[i+1]-previous])
        assert min(y) > 0
        assert [sum(y[:i//2*2])+y[i] for i in range(n)] == list(u)
        # For the complementary transpose, swap entries in every pair.
        assert [sum(y[:i//2*2])+y[i ^ 1] for i in range(n)] == [u[i ^ 1] for i in range(n)]
        block.add(sum(y))
        alone.add(sum(u))
    assert min(sum(near[:n])/(n-1)-v for v in near[:n]) > 0
    assert len(block) == len(alone) == 2**n
    print(f"Separated intervals: {len(block)} different first shares on {n} rows in each case.")


def order_two(x):
    """Exponent of 2 in a nonzero rational (sign is immaterial)."""
    x = F(x)
    assert x
    def lowbit(n):
        return (n & -n).bit_length() - 1
    return lowbit(x.numerator) - lowbit(x.denominator)


def check_scales():
    """A case where all three groups have coinciding orders before padding."""
    groups = n = 3
    jumps = [2**(2*n*(groups-1-g)) for g in range(groups)]

    def lengths(z):
        return [2*n + int((g+1)*z) - int(g*z) for g in range(groups)]

    def orders(sizes):
        return [order_two(jumps[g])-2*j-sum(sizes[g+1:])
                for g in range(groups) for j in range(1, n+1)]

    assert len(set(orders(lengths(0)))) == n
    sizes = lengths(n)
    powers = orders(sizes)
    assert len(set(powers)) == groups*n
    size = 3*sum(sizes)
    # Explicitly construct the entire matrix, including every off-block entry.
    matrix = [[0]*size for _ in range(size)]
    rows, columns, weights = [], [], []
    for g, length in enumerate(sizes):
        start = len(rows)
        m = 3*length
        scale = 10**(12*(g+1))
        # Each swapped pair has the same gap within this group.
        rows.extend(F(scale + (100*(i//6) + i%3*2 + i//3%2)*jumps[g])
                    for i in range(m))
        columns.extend(F(scale + m-i) for i in range(m))
        for i in range(m):
            row = matrix[start+i]
            row[:start] = [1]*start
            for j in range(m):
                row[start+j] = int((i//3 == j//3 and i != j) or (i%3 == 0 and j == i+4))
        w = inverse_blocks([F(1)]*m, transpose=True)
        assert order_two(sum(w)-1) == -length
        weights.append(w)

    def solve(u, transpose=False):
        result = []
        for w in weights:
            start = len(result)
            carry = sum(result)
            rhs = [a-carry for a in u[start:start+len(w)]]
            if transpose:
                z = sum(inverse_blocks(rhs, True))/(sum(w)-1)
                rhs = [z-a for a in rhs]
            block = inverse_blocks(rhs, transpose)
            assert min(block) > 0
            result.extend(block)
        return result

    x = solve(columns, True)
    assert [sum(y for y, b in zip(x, col) if not b) for col in zip(*matrix)] == columns
    y = solve(rows)
    changes = []
    for g in range(groups):
        for j in range(n):
            trial = rows.copy()
            i = 3*sum(sizes[:g]) + 6*j
            trial[i], trial[i+3] = trial[i+3], trial[i]
            y1 = solve(trial)
            assert [sum(v for b, v in zip(row, y1) if b) for row in matrix] == trial
            changes.append(sum(y1)-sum(y))
    assert [order_two(delta) for delta in changes] == powers
    totals = {sum(y)}
    for change in changes:
        totals |= {value+change for value in totals}
    assert len(totals) == 2**(n*groups)
    # Verify positivity and additivity again for every simultaneous choice.
    for bits in product((False, True), repeat=groups*n):
        trial = rows.copy()
        for t, swap in enumerate(bits):
            g, j = divmod(t, n)
            i = 3*sum(sizes[:g]) + 6*j
            if swap:
                trial[i], trial[i+3] = trial[i+3], trial[i]
        assert sum(solve(trial)) == sum(y) + sum(v for v, b in zip(changes, bits) if b)
    print(f"Three scales on {size} rows: {n} orders before padding, "
          f"{groups*n} after, {len(totals)} distinct interior laws.")


if __name__ == "__main__":
    check_levels()
    check_boundary()
    check_menus(2)
    check_menus(3)
    check_interiors()
    check_scales()
