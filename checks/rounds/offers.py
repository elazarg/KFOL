"""Binary games offering three fair draws within a finite rational list.

Call find_offer(laws) with triples of rational shares summing to one.
The result is None or a permutation of the three players and the four
parameters of a binary game. Pass these parameters to cells to see
its possible continuations in the permuted coordinates.
"""

from fractions import Fraction as F
from itertools import permutations, product

from finite_laws import finite_table


def point(r, s):
    return F(r, 2), F(s, 2), 1-F(r+s, 2)


def edge(t):
    return point(1+t, 1-t)


P, Q, Z = point(1, 0), point(0, 1), edge(0)


def cells(a, b, c, d):
    return (P, Q, edge(a)), (P, edge(-b)), (Q, edge(-c)), (edge(d),)


def outcomes(a, b, c, d):
    assert 0 < a < 1 and 0 < c < 1 and 0 < b <= 1 and 0 < d <= 1
    assert a*d == b*c
    f = point((1+d)/(1+b+d), (1+b)/(1+b+d))
    g = point(1-b*c/(b+c+d), 1-(1-a)*d/(1+b+c+d))
    h = point(1-(1-c)*b/(1+a+b+d), 1-a*d/(a+b+d))
    return {P, Q, Z, edge(a), edge(-c), f, g, h}


def find_offer(laws):
    """Decide containment, allowing any extra laws on the given list."""
    laws = {tuple(map(F, law)) for law in laws}
    if any(len(law) != 3 or sum(law) != 1 or min(law) < 0 for law in laws):
        raise ValueError("Expected nonnegative triples of total 1")
    if not {P, Q, Z} <= laws:
        return None
    for order in permutations(range(3)):
        allowed = {tuple(law[i] for i in order) for law in laws}
        high = [x-y for x, y, z in allowed if not z and 0 < y < x]
        for a, (x, y, z) in product(high, allowed):
            if not 0 < z < F(1, 2):
                continue
            b = (1-2*x)/(1-2*z)
            d = (1-2*y)/(1-2*z)
            if 0 < b <= 1 and 0 < d <= 1:
                c = a*d/b
                if 0 < c < 1 and outcomes(a, b, c, d) <= allowed:
                    return order, (a, b, c, d)
    return None


def check(params):
    a, b, c, d = params
    laws = outcomes(*params)
    actual = set()
    for x, u, v, w in product(*cells(*params)):
        actual.update(finite_table((x, u), (v, w)))
    assert laws == actual
    assert (len(laws) == 7) == (a == c and b == d and a*a == (1-2*a)*b)
    if len(laws) == 7:
        t = 1-a*a/(1-2*a+2*a*a)
        assert laws == {P, Q, Z, edge(a), edge(-a), point(t, t), point(1-a*a, 1-a*a)}
    answer = find_offer(laws)
    assert answer
    order, witness = answer
    assert outcomes(*witness) <= {tuple(law[i] for i in order) for law in laws}
    assert all(find_offer(laws - {law}) is None for law in laws)
    return laws


if __name__ == "__main__":
    grid = [F(i, 10) for i in range(1, 11)]
    trials = {(a, b, c, b*c/a) for a, b, c in product(grid[:-1], grid, grid[:-1])
              if b*c <= a }
    for n in range(3, 21):
        for i in range(1, n):
            a = F(i, n)
            if a*a < 1-2*a:
                b = a*a/(1-2*a)
                trials.add((a, b, a, b))
    counts = {7: 0, 8: 0}
    for params in sorted(trials):
        counts[len(check(params))] += 1
    print(f"{len(trials)} offers, {12*len(trials)} table selections, sizes {counts}.")
    eight = outcomes(F(1, 2), F(1, 2), F(1, 4), F(1, 4))
    assert len(eight) == 8
    for order in permutations(range(3)):
        permuted = {tuple(law[i] for i in order) for law in eight}
        assert find_offer(permuted)
        assert all(find_offer(permuted - {law}) is None for law in permuted)
    print("An eight-law offer in all six orders, every single deletion ruled out.")
