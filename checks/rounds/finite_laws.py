"""Exact checks of the finite-law criteria for two active players per round.

A law is a tuple of integer weights with a common sum. The numerical side
cells are deterministic *laws*: the rational lottery theorem supplies a
binary game with that single law. We check the offer and join operations
and the combinatorics of the criteria, not the induction over all games.
"""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, product


def grid(k, n):
    if k == 1:
        yield (n,)
        return
    for a in range(n + 1):
        for rest in grid(k - 1, n - a):
            yield (a, *rest)


def public(i, left, right):
    result = set()
    for p, q in product(left, right):
        # A tie between different laws would include the entire segment.
        assert p[i] != q[i] or p == q
        result.add(p if p[i] >= q[i] else q)
    return result


def best_response(t, gain):
    # t is twice the probability on the first action.
    return (t == 0 or gain >= 0) and (t == 2 or gain <= 0)


def join(i, j, upper, lower):
    """Compute the equilibrium laws from the four cell payoffs."""
    result = set()
    a, b = next(iter(lower))[i], next(iter(lower))[j]
    for p, q in product(upper, lower):
        # The two off-diagonal cells pay (a,0) and (0,b) to i,j.
        row = (p[i] - 0, a - q[i])
        col = (p[j] - 0, b - q[j])
        # Nonnegative gains have constant sign on each relative interior.
        # Thus one point per support suffices to decide optimality exactly.
        assert min(*row, *col) >= 0 and sum(p) == sum(q) >= max(a, b)
        for x, y in product(range(3), repeat=2):
            if (best_response(x, y*row[0] + (2-y)*row[1])
                    and best_response(y, x*col[0] + (2-x)*col[1])):
                assert x == y and x in (0, 2)
                result.add(p if x else q)
    assert result == upper | lower
    return result


def one_or_two(laws):
    if len(laws) == 1:
        return set(laws)
    assert len(laws) == 2
    for p, q in (laws, laws[::-1]):
        support = [i for i, a in enumerate(p) if a]
        if len(support) >= 2:
            return join(*support[:2], {p}, {q})
    raise AssertionError("Two vertices cannot be offered together")


def positive_coordinate(i, laws):
    """An optional law below every positive level keeps public ties harmless."""
    k = len(laws[0])
    # All original weights have been scaled by k.
    dummy = [1]*k
    dummy[(i+1) % k] += sum(laws[0]) - k
    dummy = tuple(dummy)
    assert 0 < dummy[i] < min(p[i] for p in laws)

    def level(group, optional):
        if len(group) == 1:
            return one_or_two(group + ([dummy] if optional else []))
        j = next(j for j in range(k) if len({p[j] for p in group}) > 1)
        low = min(p[j] for p in group)
        upper = level([p for p in group if p[j] > low], optional)
        lower = level([p for p in group if p[j] == low], False)
        return join(i, j, upper, lower)

    result = set()
    for a in sorted({p[i] for p in laws}):
        offer = level([p for p in laws if p[i] == a], bool(result))
        result = public(i, result, offer) if result else offer
    return result


def triple(laws):
    if sum(max(p) == sum(p) for p in laws) >= 2:
        return None
    columns = list(zip(*laws))
    for i, col in enumerate(columns):
        if len(set(col)) == 3:
            u, v, w = sorted(laws, key=lambda p: p[i])
            return public(i, one_or_two([u, v]), one_or_two([u, w]))
        if min(col) > 0:
            return positive_coordinate(i, laws)
    supports = [{k for k, x in enumerate(col) if x} for col in columns]
    for i, j in combinations(range(len(columns)), 2):
        if supports[i] and supports[i] == supports[j]:
            return join(i, j, one_or_two([p for p in laws if p[i]]),
                        one_or_two([p for p in laws if not p[i]]))
    # Check the hypotheses of the support obstruction on every rejection.
    assert all(len(set(c) - {0}) <= 1 for c in columns)
    return None


def check_triples():
    tested = realized = 0
    for k, n in ((3, 6), (4, 4), (5, 4), (6, 3)):
        points = [tuple(k*a for a in p) for p in grid(k, n)]
        for laws in combinations(points, 3):
            result = triple(laws)
            if result is not None:
                assert result == set(laws)
                realized += 1
            if k == 3:
                vertices = sum(max(p) == k*n for p in laws)
                midpoints = all(sorted(p) == [0, k*n//2, k*n//2] for p in laws)
                assert (result is None) == (vertices >= 2 or midpoints)
            tested += 1
    print(f"{tested} triples checked, {realized} constructed exactly.")


def check_families(k, width):
    """Compare every-subfamily tests, every greedy order and the graph rule."""
    edges = list(combinations(range(k), width))
    incidence = [sum(1 << i for i, e in enumerate(edges) if a in e)
                 for a in range(k)]

    @cache
    def hereditary(mask):
        if mask.bit_count() <= 1:
            return True
        supports = [mask & col for col in incidence if mask & col]
        # Check the condition directly on every immediate subfamily.
        return ((mask in supports or len(supports) > len(set(supports)))
                and all(hereditary(mask ^ (1 << i))
                        for i in range(len(edges)) if mask >> i & 1))

    @cache
    def peel(mask):
        if mask.bit_count() <= 1:
            return True
        columns = [mask & c for c in incidence]
        if mask in columns:
            return True
        options = [peel(mask ^ a) for a, b in combinations(columns, 2)
                   if a and a == b]
        assert len(set(options)) <= 1
        return any(options)

    def graph_rule(mask):
        degrees = [(mask & col).bit_count() for col in incidence]
        # At most one vertex of degree greater than one.
        return sum(d > 1 for d in degrees) <= 1

    total = (1 << len(edges)) - 1
    for mask in range(1, total + 1):
        assert peel(mask) == hereditary(mask)
        if width == 2:
            assert peel(mask) == graph_rule(mask)
    return total


def finite_table(top, bottom, row=0, col=1):
    """Compute every outcome of a two-row table, rejecting nonconstant segments.

    Partition the top probability x at best-reply changes. At fixed x,
    column mixtures sit in a simplex cut by one row incentive constraint.
    Vertices are pure columns or mixtures on edges with opposite gains.
    On an open interval the available columns and the row constraint are
    fixed, so each such vertex persists at both endpoints. The bilinear
    outcome is constant on the whole rectangle if constant at its corners.
    """
    columns = range(len(top))
    assert len(top) == len(bottom) > 0
    gain = [a[row]-b[row] for a, b in zip(top, bottom)]
    xs = {F(0), F(1)}
    for j, k in combinations(columns, 2):
        a = top[j][col] - top[k][col]
        b = bottom[j][col] - bottom[k][col]
        if a*b < 0:
            xs.add(F(b, b-a))

    by_x, by_y = {}, {}
    for x in xs:
        pay = [x*a[col]+(1-x)*b[col] for a, b in zip(top, bottom)]
        best = [j for j in columns if pay[j] == max(pay)]
        vertices = [{j: F(1)} for j in best if best_response(2*x, gain[j])]
        for j, k in combinations(best, 2):
            if gain[j]*gain[k] < 0:
                y = F(gain[k], gain[k]-gain[j])
                vertices.append({j: y, k: 1-y})
        for mix in vertices:
            outcome = tuple(sum(w*(x*top[j][i]+(1-x)*bottom[j][i])
                                for j, w in mix.items()) for i in range(len(top[0])))
            assert by_x.setdefault(x, outcome) == outcome
            assert by_y.setdefault(tuple(mix.items()), outcome) == outcome
    assert by_x
    return set(by_x.values())


def solve_square(equations):
    """Solve a square system by exact elimination, or return None if singular."""
    mat = [list(map(F, r)) for r in equations]
    for j in range(len(mat)):
        i = next((i for i in range(j, len(mat)) if mat[i][j]), None)
        if i is None:
            return None
        mat[i], mat[j] = mat[j], mat[i]
        mat[j] = [v / mat[j][j] for v in mat[j]]
        for k, row in enumerate(mat):
            if k != j and row[j]:
                mat[k] = [v - row[j]*w for v, w in zip(row, mat[j])]
    return tuple(row[-1] for row in mat)


def response_vertices(opponent_payoffs):
    """List the vertices of all opponent best-response regions.

    A vertex supported on m actions needs m-1 independent ties for best
    reply in addition to normalization. Recheck every unused deviation.
    """
    n = len(opponent_payoffs)
    m = len(opponent_payoffs[0])
    vertices = {}
    for k in range(1, min(n, m)+1):
        for support in combinations(range(n), k):
            rows = [opponent_payoffs[i] for i in support]
            for ties in combinations(range(m), k):
                system = [[1]*k+[1]]
                system.extend([row[j]-row[ties[0]] for row in rows]+[0]
                              for j in ties[1:])
                x = solve_square(system)
                if x is None or min(x) <= 0:
                    continue
                pay = [sum(t*w for t, w in zip(x, col)) for col in zip(*rows)]
                if pay[ties[0]] != max(pay):
                    continue
                active = dict(zip(support, x))
                prob = tuple(active.get(i, F(0)) for i in range(n))
                best = {j for j, val in enumerate(pay) if val == max(pay)}
                vertices[prob] = set(support), best, max(pay)
    return vertices


def finite_rectangle(table):
    """Return all vertex payoffs on a table of integer pairs.

    For each pair of prescribed supports the equilibrium set with
    those supports allowed and tied is a product of two polytopes.
    Their vertices occur in the lists below. At fixed row or column
    strategy the law cannot vary, a condition explicitly checked here.
    """
    rows = response_vertices([[cell[1] for cell in row] for row in table])
    cols = response_vertices([[cell[0] for cell in col] for col in zip(*table)])
    pairs, by_row, by_col = {}, {}, {}
    for (r, (i, j_best, b)), (s, (j, i_best, a)) in product(rows.items(), cols.items()):
        if i <= i_best and j <= j_best:
            assert by_row.setdefault(r, (a, b)) == (a, b)
            assert by_col.setdefault(s, (a, b)) == (a, b)
            pairs[r, s] = a, b
    assert pairs
    return pairs


def five():
    """The unrestricted minimum, in units of 1/22, third player gets the rest."""
    p, q, z = (11, 0), (0, 11), (11, 11)
    x, u, v = (13, 9), (5, 17), (10, 12)
    g = (8, F(34, 3))
    seen, total = set(), 0
    for i, j, k in product((p, q, x), (p, u), (q, v)):
        table = [[i, j, p, p],
                 [k, (14, 8), (7, 14), (0, 15)],
                 [q, (0, 0), (12, 10), (12, 0)],
                 [q, (0, 22), (6, 6), (20, 2)]]
        assert all(0 <= min(a, b) and a+b <= 22 for row in table for a, b in row)
        pairs = finite_rectangle(table)
        if i == p and j == p:
            expected = {p}
        elif i == x and j == p:
            expected = {x}
        elif i == q and k == q:
            expected = {q, g} if j == u else {q}
        elif (i, j, k) == (x, u, v):
            expected = {z}
        else:
            expected = {g}
        assert set(pairs.values()) == expected
        assert len(pairs) == (10 if p in expected or q in expected else 1) + (len(expected)-1)
        for (row, col), outcome in pairs.items():
            if outcome == q:
                assert col[0] == 1
            elif outcome == g and col[0] == 0:
                assert tuple(93*y for y in row) == (8, 68, 0, 17)
                assert tuple(14*y for y in col) == (0, 7, 2, 5)
            elif outcome == g:
                assert tuple(3*y for y in row) == (0, 1, 2, 0)
                assert tuple(3*y for y in col) == (1, 0, 2, 0)
            elif outcome == z:
                assert tuple(3*y for y in row) == (1, 2, 0, 0)
                assert tuple(4*y for y in col) == (3, 1, 0, 0)
        total += len(pairs)
        seen.update(pairs.values())
    assert seen == {p, q, z, x, g} and total == 49
    print(f"12 selections on 4x4, {total} equilibrium vertex pairs, five laws.")


def midpoints():
    """Do all equilibrium selections give exactly the claimed two finite sets?"""
    def law(*weights):
        return tuple(F(v, sum(weights)) for v in weights)
    p, q, z = law(1, 0, 1), law(0, 1, 1), law(1, 1, 0)
    a, b, e = law(2, 1, 0), law(1, 2, 0), law(1, 5, 0)
    g, h = law(2, 5, 1), law(35, 40, 9)
    binary, larger = set(), set()
    for x, y, v in product((p, q, a), (p, b), (q, b)):
        small = finite_table((x, y), (v, a))
        big = finite_table((x, y, p), (v, a, e))
        assert len(small) == len(big) == 1
        binary.update(small)
        larger.update(big)
        if y == p:
            expected = (x if x != q or v == q else g)
        elif x == q:
            expected = q if v == q else g
        else:
            expected = z if (x, v) == (a, b) else h
        assert big == {expected}
    assert binary == {p, q, z, a, b, law(2, 2, 1), law(4, 4, 1)}
    assert larger == {p, q, z, a, g, h}
    print("12 selections per example: seven laws on 2x2, six laws on 2x3.")


if __name__ == "__main__":
    midpoints()
    five()
    check_triples()
    graphs = sum(check_families(k, 2) for k in range(3, 7))
    triples = sum(check_families(k, 3) for k in range(3, 6))
    print(f"{graphs} nonempty graphs and {triples} three-uniform families checked.")
