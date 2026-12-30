"""Exact arithmetic checks for the private-state observation theorem."""

from fractions import Fraction as Q
from itertools import accumulate, product
from math import prod


def laws(k):
    for i in range(k):
        yield tuple(Q(i == j) for j in range(k))
    yield tuple(Q(2 * j + 2, k * (k + 1)) for j in range(k))


def simplex_grid(k, denominator, minimum):
    for row in product(range(minimum, denominator + 1), repeat=k):
        if sum(row) == denominator:
            yield tuple(Q(x, denominator) for x in row)


def check_uniform_prior():
    """One offer works for every prior, even with ties for rarest state."""
    cases = ties = 0
    for k in range(2, 5):
        targets = list(simplex_grid(k, 5, 0))
        for prior in simplex_grid(k, 8, 1):
            beta = min(prior) / 2
            for target in targets:
                entry = [beta * t / r for t, r in zip(target, prior)]
                assert all(0 <= x <= Q(1, 2) for x in entry)
                mass = sum(r * x for r, x in zip(prior, entry))
                assert mass == beta
                assert tuple(r * x / mass for r, x in zip(prior, entry)) == target
                for delta in (Q(1, 100), Q(1, 8), Q(1, 5)):
                    # Player u picks the state maximizing her own residual.
                    h = [r * delta / 2 for r in prior]
                    best = max(1 - x for x in h)
                    optimal = [x for x in h if 1 - x == best]
                    assert all(x == beta * delta < 2 * mass * delta for x in optimal)
                    cases += 1
                    ties += len(optimal) > 1
    return cases, ties


def check_conditional_lottery(payments, r, j):
    """The first j players are informed and the first two compete."""
    k = len(payments[0])
    theta = r / 2
    z = [r if i < j else Q(0) for i in range(k)]
    z[1] = r / 2
    z[0] = 1 - sum(z[1:])
    base = payments[0]
    y = [(a - theta * b) / (1 - theta) for a, b in zip(base, z)]
    assert sum(y) == 1 and min(y) > 0
    for law in payments:
        w = [a + (c - b) / theta for a, b, c in zip(z, base, law)]
        assert sum(w) == 1 and min(w[:j]) > 0 and not any(w[j:])
        assert w[0] > y[0] and w[1] < y[1]
        assert all(theta * a + (1 - theta) * b == c
                   for a, b, c in zip(w, y, law))


def check_inspection(q):
    for n in range(2, 13):
        weights = [Q(1, n**d) for d in range(len(q))]
        eps = min(weights) / n
        inspect = [eps / x for x in weights]
        # A sole inspection has equal leading state weights.
        assert all(0 < x <= Q(1, n) for x in inspect)
        assert all(x * y == eps for x, y in zip(weights, inspect))
    bets = [Q(1, 4) + sign * (p - Q(1, len(q))) / 8
            for p in q for sign in (-1, 1)]
    assert (max(bets) <= Q(1, 4)) == (len(set(q)) == 1)
    assert min(bets) > 0 and 1 - max(bets) >= Q(5, 8)


def check_challenges(pi, c, q):
    for b in (0, 1):
        for p in q:
            # Inspection counts as missing the named action.
            hit = c + (pi[b] - 1) / 16
            miss = c + pi[b] / 16
            assert 0 < hit < miss < 1
            for x in (Q(0), pi[b] / 2, pi[b], (1 + pi[b]) / 2, Q(1)):
                value = p * (x * hit + (1 - x) * miss) + (1 - p) * c
                assert (value > c) == (p > 0 and x < pi[b])
                if x == pi[b]:
                    assert value == c


def check_transfers(k, j, q, target):
    m = k - 1
    u = m
    central = Q(3, 4 * m)
    t = central ** 2 / (128 * m)
    pi = t, 1 - t
    alpha = t ** (m - 1)
    average = [sum(w * x for w, x in zip(q, col)) for col in zip(*target)]
    beta = (Q(1, 4) - t ** m * average[u]) / (1 - t ** m)
    r = (1 - beta) / m
    values = [[law[i] if i < j else average[i] for i in range(k)]
              for law in target]
    # Accumulate conditional returns of the ordinary actions.
    returns = [[[Q(0), Q(0)] for _ in range(m)] for _ in q]
    play = Q(0)
    for actions in product((0, 1), repeat=m):
        payments = []
        mass = prod(pi[a] for a in actions)
        for d, p in enumerate(q):
            if any(actions):
                law = [r] * m + [beta]
                for i, a in enumerate(actions):
                    if a:
                        payer = 1 if i == 0 else 0
                        transfer = alpha * (values[d][i] - r)
                        law[i] += transfer
                        law[payer] -= transfer
                assert sum(law) == 1 and min(law) > 0 and max(law) < Q(1, 2)
            else:
                law = target[d]
            payments.append(law)
            for i, a in enumerate(actions):
                returns[d][i][a] += mass / pi[a] * law[i]
            play += p * mass * law[u]
        if j >= 2 and any(actions):
            check_conditional_lottery(payments, central, j)
    for i in range(m):
        gains = []
        for d in range(len(q)):
            zero, one = returns[d][i]
            assert 0 < one < Q(1, 2)
            assert zero - one == alpha * (target[d][i] - values[d][i])
            if i < j:
                assert zero == one
            gains.append(zero - one)
        assert sum(x * y for x, y in zip(q, gains)) == 0
    assert play == Q(1, 4)
    check_challenges(pi, play, q)


def check_private_state():
    cases = lotteries = 0
    distributions = ((Q(1), Q(0)), (Q(2, 3), Q(1, 3)),
                     (Q(1, 2), Q(1, 2), Q(0)), (Q(1, 3),) * 3)
    for q in distributions:
        check_inspection(q)
        for k in range(3, 7 if len(q) == 2 else 5):
            for j in range(1, k):
                if min(q) == 0 and j == 1:
                    continue
                for target in product(laws(k), repeat=len(q)):
                    check_transfers(k, j, q, target)
                    cases += 1
                    if j >= 2:
                        lotteries += 2 ** (k - 1) - 1
    return cases, lotteries


def check_reflections():
    """Evaluate leading terms at both single signals and the joint one."""
    count = 0
    weights = (Q(2), Q(7), Q(5), Q(3))
    for ranks in product(range(4), repeat=4):
        a = 0
        for b, c in product(range(1, 4), repeat=2):
            if min(ranks[b], ranks[c]) <= ranks[a]:
                continue
            # Each pair gives a leading exponent and a coefficient.
            x, y = [Q(1)] * 4, [Q(1)] * 4
            x[a] = y[a] = Q(0)
            x[c] = y[b] = Q(1, 2)
            left, right = x[b] * (1 - y[b]), (1 - x[c]) * y[c]

            def signal(d, ordinary, target, factor):
                if d == a:
                    return (ranks[target] - ranks[a],
                            factor * weights[target] / weights[a])
                return 0, ordinary[d]

            x1 = [signal(d, x, b, left) for d in range(4)]
            y1 = [signal(d, y, c, right) for d in range(4)]
            x0 = [(0, 1 - t) if t < 1 else (4, 1) for t in x]
            y0 = [(0, 1 - t) if t < 1 else (4, 1) for t in y]

            def cell(rows, cols):
                return [(r + s + t, w * v * u)
                        for r, w, (s, v), (t, u)
                        in zip(ranks, weights, rows, cols)]

            for terms, state in ((cell(x1, y0), b), (cell(x0, y1), c)):
                assert terms[a] == terms[state]
                assert all(r > terms[a][0] for d, (r, _) in enumerate(terms)
                           if d not in (a, state))
            joint = cell(x1, y1)
            assert joint[a] == (ranks[b] + ranks[c] - ranks[a],
                                left * right * weights[b] * weights[c] / weights[a])
            assert joint[a][0] > joint[b][0]
            for d in range(1, 4):
                assert joint[d] == (ranks[d], x[d] * y[d] * weights[d])
            count += 1
    return count


def reflect(gaps, a, b, c):
    z = list(accumulate(gaps, initial=0))
    assert z[a] < min(z[b], z[c])
    z[a] = z[b] + z[c] - z[a]
    z.sort()
    return [y - x for x, y in zip(z, z[1:])]


def compare_sum(gaps, coeff):
    """Reduce an integer linear form by comparing neighboring gaps."""
    while max(coeff) > 0 > min(coeff):
        hi, lo = max(coeff), min(coeff)
        i, j = coeff.index(hi), coeff.index(lo)
        x, y = gaps[i], gaps[j]
        fixed = [k for k in range(len(gaps)) if k not in (i, j)]
        gaps = [min(x, y)] + [gaps[k] for k in fixed]
        coeff = [hi + lo] + [coeff[k] for k in fixed]
        if x != y:
            gaps.append(abs(x - y))
            coeff.append(hi if x > y else lo)
    return (max(coeff) > 0) - (min(coeff) < 0)


def check_gaps():
    cases = 0
    for size in range(2, 5):
        for data in product(range(1, 4), repeat=size):
            gaps = list(data)
            assert reflect(gaps, 0, 1, -1) == gaps[1:] + gaps[:1]
            add = reflect(gaps, -2, -1, -1)
            x, y = gaps[-2:]
            assert add == gaps[:-2] + [x + y, y]
            cut = reflect(add[-1:] + add[:-1], 0, 1, -2)
            assert cut == gaps[:-2] + [y, x]
            cut = reflect(gaps[-1:] + gaps[:-1], 0, 1, -2)
            assert cut == gaps[:-2] + [min(x, y), abs(x - y)]
            for c in product(range(-3, 4), repeat=size):
                total = sum(a * b for a, b in zip(gaps, c))
                assert compare_sum(gaps, list(c)) == (total > 0) - (total < 0)
                cases += 1
    return cases


if __name__ == "__main__":
    offers, ties = check_uniform_prior()
    print("Prior, target and offer triples checked:", offers)
    print("Triples with multiple least likely states:", ties)
    cases, lotteries = check_private_state()
    print("Private-state targets checked:", cases)
    print("Conditional lottery tuples checked:", lotteries)
    print("Reflection choices checked:", check_reflections())
    print("Gap combinations checked:", check_gaps())
