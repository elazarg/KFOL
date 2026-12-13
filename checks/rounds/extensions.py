"""Exact finite checks for the noise and private-bit constructions."""
from fractions import Fraction as Q
from itertools import combinations, product


def certificates():
    """All nonconstant monotone functions on four labelled bits."""
    subsets = [frozenset(i for i in range(4) if mask >> i & 1)
               for mask in range(1, 16)]

    def extend(prefix, rest):
        for i, group in enumerate(rest):
            yield prefix + [group]
            yield from extend(prefix + [group],
                              [s for s in rest[i + 1:] if not group <= s])

    yield from extend([], subsets)


def check_menus():
    # All rows below are gains over the baseline for the row player.
    # Take c = 1/2, v = 1/4 and passing share at most 1/4.
    count = 0
    for groups in certificates():
        columns = range(4 + len(groups))
        equations = []
        for bit in range(4):
            coeff = [Q(i == bit) for i in range(4)]
            coeff += [-Q(bit in group, len(group)) for group in groups]
            equations.append([x / 4 for x in coeff])
        for truth in product((False, True), repeat=4):
            checks = [[Q(i == bit, 4) * (-1 if truth[bit] else 1)
                       for i in columns] for bit in range(4)]
            winners = [a for a, group in enumerate(groups)
                       if all(truth[bit] for bit in group)]
            if winners:
                # Test a mixture over all true certificates.
                strategy = [Q(0)] * len(columns)
                for a in winners:
                    mass = Q(1, 2 * len(winners))
                    strategy[4 + a] = mass
                    for bit in groups[a]:
                        strategy[bit] += mass / len(groups[a])
                assert sum(strategy) == 1
                for row in equations + checks:
                    gain = sum(x * y for x, y in zip(strategy, row))
                    assert gain == 0 if row in equations else gain <= 0
            else:
                # A positive combination of allowed deviations beats
                # the baseline in every column, even for mixed columns.
                for col in columns:
                    gain = sum((1 if truth[b] else -5) * equations[b][col]
                               + (0 if truth[b] else 6) * checks[b][col]
                               for b in range(4))
                    assert gain > 0
            count += 1
    assert count == 166 * 16
    return count


def allocations(n, k):
    if k == 1:
        yield (Q(n, 6),)
    else:
        for a in range(n + 1):
            for rest in allocations(n - a, k - 1):
                yield (Q(a, 6),) + rest


def check_departures():
    count = 0
    for k in range(3, 7):
        players = set(range(k))
        for target in allocations(6, k):
            def exit_share(i, others):
                if not others:
                    return target[i]
                if len(others) == 1:
                    j, = others
                    return Q(1, 2) + (target[i] - target[j]) / (2 * k)
                if len(others) == k - 1:
                    return Q(1, 2) if i == 0 else Q(1, 2 * (k - 1))
                return Q(1, len(others) + 1)

            for size in range(1, k):
                for group in combinations(range(k), size):
                    left = set(group)
                    current = 1 - sum(exit_share(i, left - {i}) for i in left)
                    switching = sum(exit_share(i, left) for i in players - left)
                    assert switching > current >= 0
                    if size == 1:
                        assert switching - current == (
                            Q(k - 3, 2) + Q(1, 2 * k) + target[group[0]] / 2)
                    count += 1
    return count


if __name__ == "__main__":
    print("Monotone function and input pairs checked:", check_menus())
    print("Target and partial departure pairs checked:", check_departures())
