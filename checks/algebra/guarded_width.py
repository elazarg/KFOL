"""Check the sharp width obstruction for several guarded owners.

The carrier has two labelled stars, with a central edge of colour 1.
Player 0 is either the only missing owner or allowed as well. Check the
two local induction arguments, the witness and the effect of dropping
any one of the 2*k+2 required inputs, using exact winner sets.
"""

from itertools import product


ZERO, SPECIAL, TEST, TOP = range(4)


def token(side, colour, k):
    return 4 + side*k + colour


def graph(k):
    a, b = (token(side, 0, k) for side in range(2))
    edges = {frozenset((a, b)): 1}
    for side, root in enumerate((a, b)):
        for d in range(1, k):
            edges[frozenset((root, token(side, d, k)))] = d
    return a, b, edges


def point(i):
    return frozenset([i])


def star(d, y, z):
    return point(d) if point(d) in (y, z) else y | z


def actual_reset(x, y):
    return y if len(y) == 1 else x | y


def actual_guard(d, x, y, z):
    return actual_reset(star(d, y, z), x)


def top_tests(tokens, edges, k):
    """Construct one single-mark assignment for each token and other end."""
    for u in tokens:
        for fill in range(1, k):
            val = {v: point(fill) for v in tokens}
            val[u] = point(0)
            for edge, d in edges.items():
                if u in edge:
                    for v in edge - {u}:
                        val[v] = point(d)
            yield val


def small_assignment(k, missing):
    """Return the separating observer and token values on the inputs used."""
    a, b, _ = graph(k)
    if missing in (a, b):
        return 1, {z: point(0) for z in range(4, 2*k+4) if z != missing}
    side, j = (0, 0) if missing == TEST else divmod(missing-4, k)
    val = {token(side, 0, k): point(j)}
    other = next(x for x in range(k) if x not in (j, 1))
    for d in range(k):
        val[token(1-side, d, k)] = point(other)
        if d and d != j:
            val[token(side, d, k)] = point(d)
    return j, val


def check(k):
    a, b, edges = graph(k)
    tokens = range(4, 2*k+4)
    carrier = range(2*k+4)
    owners = range(k)

    def val(x):
        return (ZERO, SPECIAL, ZERO)[x] if x < TOP else TOP

    def take(r, contribution):
        if r >= TOP:
            return r
        if r == TEST:
            return TOP if contribution == TOP else TEST
        return max(r, contribution)

    def reset(x, y):
        return take(y, val(x))

    def contribution(d, y, z):
        if min(y, z) > TOP:
            edge = frozenset((y, z))
            if edges.get(edge) != d:
                return TOP
            return SPECIAL if edge == {a, b} else ZERO
        if max(y, z) >= TOP:
            return TOP
        if d == 0 and TEST in (y, z):
            return ZERO
        return max(val(y), val(z))

    def guard(d, r, y, z):
        return take(r, contribution(d, y, z))

    # At a nontoken root, TOP is exactly the possibility of a win for
    # observer 0. Every nontoken child is ambiguous in this test.
    assignments = list(top_tests(tokens, edges, k))
    for d, y, z in product(owners, tokens, tokens):
        possible = any(0 in star(d, v[y], v[z]) for v in assignments)
        assert possible == (contribution(d, y, z) == TOP)
    for d, r, y, z in product(owners, range(4), carrier, carrier):
        if min(y, z) > TOP:
            continue
        possible = r == TOP or max(y, z) >= TOP
        assert possible == (guard(d, r, y, z) == TOP)
    for x, r in product(carrier, range(4)):
        assert (reset(x, r) == TOP) == (x >= TOP or r == TOP)

    # The values at token and test roots can only be that root or TOP.
    # Omitting ZERO precludes a ZERO result, and omitting any other
    # required input admits the following exact test of ZERO and SPECIAL.
    assert all(take(r, c) in (r, TOP) for r in range(TEST, 2*k+4)
               for c in (ZERO, SPECIAL, TOP))
    count = 0
    for missing in [TEST, *tokens]:
        obs, witness = small_assignment(k, missing)
        witness[ZERO] = frozenset(set(owners) - {obs})
        witness[SPECIAL] = frozenset(owners)
        if missing != TEST:
            assert obs != 0
            witness[TEST] = point(0)
        # Outputs TOP need no constraint. A TOP argument either propagates
        # to TOP or is ignored at a token root.
        witness[TOP] = frozenset(owners)

        def preserved(out, actual):
            if out == TOP:
                return True
            assert out != missing
            if out in (ZERO, SPECIAL):
                return len(actual) > 1 and (obs in actual) == (out == SPECIAL)
            return actual == witness[out]

        for x, y in product(witness, repeat=2):
            assert preserved(reset(x, y), actual_reset(witness[x], witness[y]))
        for d, x, y, z in product(owners, witness, witness, witness):
            out = guard(d, x, y, z)
            result = actual_guard(d, witness[x], witness[y], witness[z])
            assert preserved(out, result)
            count += 1

    centre = guard(1, ZERO, a, b)
    assert centre == SPECIAL
    rhs = ZERO
    transported = centre
    for d in range(1, k):
        for side, root in enumerate((a, b)):
            rhs = reset(guard(d, ZERO, root, token(side, d, k)), rhs)
        transported = guard(d, ZERO, transported, TEST)
    assert rhs == ZERO and transported == SPECIAL
    assert guard(0, ZERO, centre, TEST) == ZERO
    assert reset(reset(centre, TEST), ZERO) == ZERO
    print(f"{k} players, {len(carrier)} elements, {count} guard checks and both witnesses.")


if __name__ == "__main__":
    for players in range(3, 7):
        check(players)
