#!/usr/bin/env python3
"""Check guarded choice and independence at widths five and six.

Run with Python 3.9 or later. A and B are atoms, N their union, and
P its extension by an outside winner. Strings denote tuples in powers
of this four-element algebra. The final example is the six-element
algebra used for the lower bound on the number of variables.
"""

from functools import cache
from itertools import product


def laws(f, h, r, a, b, u, v):
    """Evaluate (B1) through (B9), with v playing c in (B9)."""
    def join(x, y):
        return f(f(x, r), f(y, r))

    def action(x):
        return h(r, f(x, a), b)

    return (
        f(r, r) == r,
        h(r, a, b) == h(r, b, a),
        h(r, a, a) == f(a, r),
        h(r, f(u, a), f(v, b)) == join(h(r, f(u, a), b), h(r, a, f(v, b))),
        f(h(a, u, b), r) == f(f(h(r, u, b), a), r),
        action(join(u, v)) == join(action(u), action(v)),
        h(r, f(u, r), b) == f(b, h(r, u, b)),
        h(r, h(a, u, b), b) == action(u),
        h(r, action(u), v) == h(r, v, h(r, h(a, u, v), b)),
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
    if number in (2, 5, 7):
        carrier, r, p, q = base, "NN", "AP", "PA"
    elif number == 4:
        carrier = [x + "P" for x in base] + ["APN", "PAN"]
        r, p, q = "NNP", "APN", "PAN"
    elif number == 6:
        carrier = ["B" + x for x in square] + ["NAP", "PAP", "BPA"]
        r, p, q = "BNN", "NAP", "BPA"
    elif number == 8:
        carrier = [x + "P" for x in base] + ["NNN", "ANP"]
        r, p, q = "NNN", "ANP", "PAP"
    else:
        raise ValueError(number)
    indices = range(2 if number in (4, 5) else 1)
    levels = range(2 if number in (5, 6) else 1)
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
            if number == 2 and (y[0], z[0]) == (p, q):
                return ("P" + root[1], 0, 0)
            if number == 7 and pair == {p, q}:
                return ("P" + root[1], 0, 0)
        if root == r:
            if number == 4 and pair == {p, q}:
                return (r, 1 - i, 0)
            if number == 5 and pair == {p, q}:
                return (r, i, max(i, j))
            if number == 6 and pair == {"PAP", q}:
                return (r, 0, 1)
            if number == 8 and pair == {p, q}:
                return (r, 0, 0)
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
    if number == 3:
        return range(2), max, lambda x, y, z: 1
    if number == 9:
        return six()
    return powers(number)


def check(name, model, omitted=None):
    """Check closure first, then all equations on all five-tuples."""
    values, f, h = model
    f, h = cache(f), cache(h)
    for arity, operation in ((2, f), (3, h)):
        for args in product(values, repeat=arity):
            if operation(*args) not in values:
                raise AssertionError((name, "closure", args, operation(*args)))

    witness = None
    for args in product(values, repeat=5):
        for index, holds in enumerate(laws(f, h, *args), 1):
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
        print(f"only B{omitted} fails, e.g. at {witness}")
    return count


def check_exchange(number):
    """Replace (B8) and (B9) by exchange with an arbitrary middle root."""
    values, f, h = example(number)
    f, h = cache(f), cache(h)
    witness = None
    for r, b, a, d, c, u in product(values, repeat=6):
        left = h(r, h(a, h(c, u, b), d), b)
        right = h(r, h(a, f(u, c), d), b)
        if left != right:
            if number != 9:
                raise AssertionError((number, "exchange", r, b, a, d, c, u))
            if witness is None:
                witness = (r, b, a, d, c, u)
    if number == 9 and witness is None:
        raise AssertionError("Q must fail exchange")
    return len(values) ** 6


def main():
    total = check("F", ("ABNP", reset, guarded))
    for index in range(1, 10):
        total += check(f"Model {index}", example(index), index)
    values, f, h = six()
    for e in range(5):
        total += check(f"Q minus {e}", ([x for x in values if x != e], f, h))
    print(f"Checked {total} five-tuples in all.")
    total = sum(check_exchange(i) for i in (1, 2, 3, 4, 5, 6, 7, 9))
    print(f"Exchange holds in models 1 to 7 and fails in Q ({total} six-tuples).")


if __name__ == "__main__":
    main()
