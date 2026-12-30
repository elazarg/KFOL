"""Enumerate the two-player unary and binary term operations and test the
positive-DNF criteria against the closure for all eight signatures.

A label is a nonempty two-bit mask. A term operation is encoded by the
two bit sets of rows on which its respective winners are possible.
"""

from itertools import product


def closure(columns, all_rows, constants, swap):
    result = set(columns)
    if constants & 1:
        result.add((all_rows, 0))
    if constants & 2:
        result.add((0, all_rows))
    pending = list(result)
    while pending:
        a, b = pending.pop()
        new = {(b, a)} if swap else set()
        for c, d in result:
            new.update(((a | c, b & d), (a & c, b | d)))
        pending.extend(new - result)
        result.update(new)
    return result


def check(n):
    rows = list(product(range(1, 4), repeat=n))
    all_rows = (1 << len(rows)) - 1
    columns = [tuple(sum(1 << i for i, row in enumerate(rows) if row[j] & bit)
                     for bit in (1, 2)) for j in range(n)]
    pure = sum(1 << i for i, row in enumerate(rows) if 3 not in row)
    endpoints = {x: 1 << rows.index((x,)*n) for x in (1, 2, 3)}

    # Minimal true tuples give a positive DNF for each monotone bit.
    above = [sum(1 << i for i, y in enumerate(rows)
                 if all(u | v == v for u, v in zip(x, y))) for x in rows]
    bits = {}
    for f in range(all_rows + 1):
        if any(f >> i & 1 and upper & ~f for i, upper in enumerate(above)):
            continue
        bits[f] = [x for i, x in enumerate(rows) if f >> i & 1
                   and not any(i != j and f >> j & 1 and upper >> i & 1
                               for j, upper in enumerate(above))]

    candidates = {(a, b) for a, b in product(bits, repeat=2) if a | b == all_rows}
    for constants, swap in product(range(4), range(2)):
        accepted = set()
        for a, b in candidates:
            if swap:
                if a & b & pure:
                    continue
                if not constants and not a & b & endpoints[3]:
                    continue
            else:
                if not constants & 1 and a & endpoints[2]:
                    continue
                if not constants & 2 and b & endpoints[1]:
                    continue
                if not all(any(i & 1 and j & 2 for i, j in zip(x, y))
                           for x, y in product(bits[a], bits[b])):
                    continue
            accepted.add((a, b))
        assert accepted == closure(columns, all_rows, constants, swap)
    print(f"Arity {n}: {len(candidates)} nonempty monotone tables, eight signatures.")


if __name__ == "__main__":
    check(1)
    check(2)
