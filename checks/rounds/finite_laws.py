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


def breakpoints(gains):
    """Probabilities at the endpoints or an isolated indifference."""
    at_one, at_zero = gains
    yield F(0)
    yield F(1)
    if at_one * at_zero < 0:
        yield -at_zero / (at_one - at_zero)


def finite_table(a, b, c, d):
    """Compute all laws of a two-by-two table, detecting equilibrium lines.

    Between successive breakpoints both best-response correspondences
    have fixed support conditions. Equilibrium rectangles are closed at
    their endpoints. A bilinear outcome constant on the corners is
    constant throughout. Two equilibria on one horizontal or vertical
    line generate the whole interval between them.
    """
    row = (a[0]-c[0], b[0]-d[0])
    col = (a[1]-b[1], c[1]-d[1])
    values = {}
    for x, y in product(breakpoints(col), breakpoints(row)):
        if not (best_response(2*x, y*row[0] + (1-y)*row[1])
                and best_response(2*y, x*col[0] + (1-x)*col[1])):
            continue
        outcome = tuple(x*y*r + x*(1-y)*s + (1-x)*y*t + (1-x)*(1-y)*u
                        for r, s, t, u in zip(a, b, c, d))
        for (v, w), old in values.items():
            assert (v != x and w != y) or old == outcome
        values[x, y] = outcome
    assert values
    return set(values.values())


def seven():
    """Every selection in the smallest binary example with three midpoints."""
    def law(*weights):
        return tuple(F(v, sum(weights)) for v in weights)
    p, q, z = law(1, 0, 1), law(0, 1, 1), law(1, 1, 0)
    a, b = law(2, 1, 0), law(1, 2, 0)
    result = set()
    for x, y, v in product((p, q, a), (p, b), (q, b)):
        values = finite_table(x, y, v, a)
        assert len(values) == 1
        result.update(values)
    assert result == {p, q, z, a, b, law(2, 2, 1), law(4, 4, 1)}
    print("12 continuation selections, exactly seven equilibrium laws.")


if __name__ == "__main__":
    seven()
    check_triples()
    graphs = sum(check_families(k, 2) for k in range(3, 7))
    triples = sum(check_families(k, 3) for k in range(3, 6))
    print(f"{graphs} nonempty graphs and {triples} three-uniform families checked.")
