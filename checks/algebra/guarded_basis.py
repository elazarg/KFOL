#!/usr/bin/env python3
"""Check the compact basis, the intermediate laws, and their independence.

Run with Python 3.9 or later. A and B are atoms, N their union, and
P its extension by an outside winner. Strings denote tuples in powers
of this four-element algebra. The final example is the six-element
algebra used for the lower bound on the number of variables.
"""

from functools import cache
from itertools import product


def laws(f, h, r, a, b, u, v):
    """Evaluate (B1) through (B7), with v playing c in (B7)."""
    def join(x, y):
        return f(f(x, r), f(y, r))

    def action(x):
        return h(r, f(x, a), b)

    return (
        f(r, r) == r,
        h(r, a, a) == f(a, r),
        h(r, f(u, a), f(v, b)) == join(h(r, b, f(u, a)), h(r, f(v, b), a)),
        f(h(a, u, b), r) == f(f(h(r, u, b), a), r),
        action(join(u, v)) == join(action(u), action(v)),
        h(r, f(u, r), b) == f(b, h(r, u, b)),
        h(r, h(r, h(a, u, b), b), v) == h(r, h(r, h(a, u, v), b), v),
    )


def compact(f, h, r, a, b, t, c):
    """The four equations. Only the projection uses modified operations."""
    def g(x, y):
        return f(h(x, x, x), h(y, y, y))

    def k(x, y, z):
        v = h(x, y, z)
        return f(v, v)

    z = g(c, k(r, g(t, r), b))
    return (
        g(r, r) == r,
        f(z, z) == g(k(r, c, c), g(b, k(r, t, b))),
        laws(f, h, r, a, b, t, c)[2],
        h(r, f(h(c, a, b), h(r, h(a, h(r, t, b), c), b)), c)
        == h(r, h(r, f(t, a), b), c),
    )


def reset(x, y):
    if y in "AB":
        return y
    return "P" if "P" in (x, y) else "N"


def guarded(x, y, z):
    if x in "AB" or "A" in (y, z):
        return x
    return "P" if "P" in (x, y, z) else "N"


def powers(number):
    """Build a modified power. The last two coordinates store index and level."""
    square = ["NN", "NP", "PN", "PP"]
    base = square + ["AP", "PA"]
    if number in (3, 4, 6):
        carrier, r, p, q = base, "NN", "AP", "PA"
    elif number == 5:
        carrier = ["B" + x for x in square] + ["NAP", "PAP", "BPA"]
        r, p, q = "BNN", "NAP", "BPA"
    else:
        raise ValueError(number)
    indices = range(2 if number == 4 else 1)
    levels = range(2 if number in (4, 5) else 1)
    values = [(x, 0, 0) for x in carrier if x != r]
    values += [(r, i, j) for i in indices for j in levels]

    def f(x, y):
        target = "".join(map(reset, x[0], y[0]))
        if target == r:
            return (r, y[1], max(x[2], y[2]))
        return (target, 0, 0)

    def h(x, y, z):
        root, i, j = x
        pair = {y[0], z[0]}
        target = "".join(map(guarded, root, y[0], z[0]))
        if root in square:
            if number == 3 and (y[0], z[0]) == (p, q):
                return ("P" + root[1], 0, 0)
            if number == 6 and pair == {p, q}:
                return ("P" + root[1], 0, 0)
        if root == r:
            if number == 4 and pair == {p, q}:
                return (r, i, max(i, j))
            if number == 5 and pair == {"PAP", q}:
                return (r, 0, 1)
        if target == r:
            return (r, i, max(j, y[2], z[2]))
        return (target, 0, 0)

    return values, f, h


def six():
    """Return Q with the tables of the four-variable obstruction."""
    table_f = ["012345", "012345", "512345", "512345", "414444", "512345"]
    table_h0 = ["005545", "005555", "555045", "550545", "454444", "555545"]

    def f(x, y):
        return int(table_f[x][y])

    def h(x, y, z):
        if x == 0:
            return int(table_h0[y][z])
        if x in (2, 3, 5) and 4 in (y, z) and 1 not in (y, z):
            return 4
        return x

    return range(6), f, h


def example(number):
    if number == 1:
        return range(2), lambda x, y: 0, lambda x, y, z: 0
    if number == 2:
        return range(2), max, lambda x, y, z: 1
    if number == 7:
        return six()
    return powers(number)


def check(name, model, omitted=None, identities=laws):
    """Check closure first, then all equations on all five-tuples."""
    values, f, h = model
    f, h = cache(f), cache(h)
    for arity, operation in ((2, f), (3, h)):
        for args in product(values, repeat=arity):
            if operation(*args) not in values:
                raise AssertionError((name, "closure", args, operation(*args)))

    witness = None
    for args in product(values, repeat=5):
        for index, holds in enumerate(identities(f, h, *args), 1):
            if not holds:
                if index != omitted:
                    raise AssertionError((name, "unexpected failure", index, args))
                if witness is None:
                    witness = args
    if omitted is not None and witness is None:
        raise AssertionError((name, "no failure", omitted))
    count = len(values) ** 5
    print(f"{name} ({len(values)} elements, {count} tuples)", end=" ")
    if omitted is None:
        print("all laws hold")
    else:
        print(f"only equation {omitted} fails, e.g. at {witness}")
    return count


def main():
    models = (
        example(1),
        (range(2), lambda x, y: x, lambda x, y, z: x),
        (range(2), lambda x, y: y, lambda x, y, z: z),
        six(),
    )
    print("Four-equation basis")
    compact_total = check("F", ("ABNP", reset, guarded), identities=compact)
    for i, model in enumerate(models, 1):
        compact_total += check(f"Witness {i}", model, i, compact)
    print(f"Checked {compact_total} five-tuples for the four equations.")
    print("Seven intermediate laws")
    total = check("F", ("ABNP", reset, guarded))
    for index in range(1, 8):
        total += check(f"Model {index}", example(index), index)
    values, f, h = six()
    for e in range(5):
        total += check(f"Q minus {e}", ([x for x in values if x != e], f, h))
    print(f"Checked {total} five-tuples for the seven equations.")


if __name__ == "__main__":
    main()
