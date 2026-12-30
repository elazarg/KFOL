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


def evaluate(top_left, top_right, bottom_left, bottom_right):
    """Compute every law of every selection, checking that the result is finite."""
    result = set()
    for x, u, v, y in product(top_left, top_right, bottom_left, bottom_right):
        result.update(finite_table((x, u), (v, y)))
    return result


def add_law(laws, new):
    """Extend a realization with two unique losses by one more law."""
    assert {P, Q, Z} <= laws and new not in laws
    x, y, z = new
    h = F(1, 2)
    assert x > 0 and y > 0 and z >= 0 and x+y+z == 1
    if y >= h:
        rotated = {(b, a, c) for a, b, c in laws}
        return {(b, a, c) for a, b, c in add_law(rotated, (y, x, z))}
    if x > h:
        return evaluate(laws, [P], [Q, (1, 0, 0)], [new])

    u2 = min([b for _, b, _ in laws if b] + [y/(1-2*y)])/2
    w2 = h-u2*(1-2*y)/(2*y)
    w1 = (x+min(h, x/(1-2*x)))/2 if x < h else (h+1-w2)/2
    u1 = h-w1*(1-2*x)/(2*x)
    assert 0 < u1 < w1 and u1+u2 <= 1 and 0 < w2 < h and w1+w2 <= 1
    u = u1, u2, 1-u1-u2
    w = w1, w2, 1-w1-w2
    return evaluate(laws, [P, u], [Q], [w])


def check_extensions():
    a = F(1, 3)
    start = outcomes(a, a, a, a)
    assert len(start) == 7
    possibilities = {(F(i, d), F(j, d), F(d-i-j, d))
                     for d in range(2, 13) for i in range(1, d)
                     for j in range(1, d-i+1)}
    for law in sorted(possibilities - start):
        assert add_law(start, law) == start | {law}
    print(f"Two unique losses: {len(possibilities - start)} one-law extensions.")

    # A rejected eight-law list. Completeness of first-share classes
    # makes the extra loss unavoidable for every offer.
    extra = F(2, 3), F(0), F(1, 3)
    rejected = start | {extra}
    assert find_offer(rejected)
    assert not find_offer({t for t in rejected if t[0] != extra[0]})
    assert sum(c == 0 for a, b, c in rejected) == 3
    assert sum(b == 0 for a, b, c in rejected) == 2

    # In the accepted example the second loss shares a class with V.
    c, u, v, w = cells(2*a, 2*a, a, a)
    e = a, F(0), 2*a
    valid = evaluate(c, u, v+(e,), w+(e,))
    assert len(valid) == 14 and find_offer(valid)
    assert {t for t in valid if not t[0]} == {Q}
    assert {t for t in valid if not t[1]} == {P, e}
    assert {t for t in valid if not t[2] and t[0] < F(1, 2)} == {edge(-a)}
    assert not find_offer({t for t in valid if t[0] != a})

    def inverse(f):
        x, y, _ = f
        return F(1, 2)+a-a/(2*x), y/(1-2*y)

    pool = {inverse(t) for t in valid if t[0] and 2*t[1] != 1}
    assert all(t in valid or t[:2] in pool for t in u+w)
    print("One unique loss: 8-law obstruction and 14-law realization (36 selections).")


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
    check_extensions()
