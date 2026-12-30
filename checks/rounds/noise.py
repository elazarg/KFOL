"""Exact finite checks for the pair constructions used with noisy answers."""
from fractions import Fraction as Q
from itertools import count, product


def laws(k, units, total):
    if k == 1:
        yield (Q(units, total),)
    else:
        for n in range(units + 1):
            for rest in laws(k - 1, units - n, total):
                yield (Q(n, total),) + rest


def replies(a, b):
    """Break points and one interior sample per interval of best replies."""
    points = [Q(0), Q(1)]
    if a * b < 0:
        points.insert(1, b / (b - a))
    return points + [(x + y) / 2 for x, y in zip(points, points[1:])]


def admits(p, gain):
    return gain == 0 or p == (gain > 0)


def check_gate():
    """The two selectors are roles 0 and 1. Input X is already clipped."""
    cases = 0
    for c in (Q(1, 3), Q(1, 2), Q(2, 3)):
        for d in (Q(1, 5), Q(7, 41), Q(1, 12)):
            for x, y, _ in laws(3, 6, 6):
                if x < c:
                    continue
                equilibria = set()
                for r in replies(0, y - (1 - d)):
                    for s in replies(c - x, -d):
                        if (admits(r, s * (c - x) - (1 - s) * d)
                                and admits(s, (1 - r) * (y - (1 - d)))):
                            equilibria.add((r, s))
                expected = {(0, 0), (1, 1)} if x == c else {(0, 0)}
                assert equilibria == expected
                cases += 1
    return cases


def antichains(family):
    """Nonempty families of incomparable nonempty bit masks."""
    for j, w in enumerate(family):
        yield [w]
        for rest in antichains([x for x in family[j + 1:] if x & w != w]):
            yield [w] + rest


def check_codes():
    cases = layers = 0
    for b in range(1, 7):
        masks = range(1 << b)
        choices = {s: [t for t in masks if s & t == t] for s in masks}
        if b == 4:
            z = [sum(4 + (0 if t >> j & 1 else 2 ** j) for j in range(b))
                 for t in masks]
            c = 2 * max(z) + 3
            for family in antichains(list(masks)[1:]):
                side = {c - z[w] for w in family}
                assert min(side) * 2 > max(side)
                for s in masks:
                    yes = any(c - z[t] in side for t in choices[s])
                    assert yes == any(w & s == w for w in family)
                    cases += 1
        # Encode an entire subtotal in the low bits of one reciprocal.
        ell = (5 * b).bit_length()
        scale = 1 << ell
        z = [5 * b - t.bit_count() for t in masks]
        for a_sum in range(1, 5 * b + 1):
            # Indifference in [[x,1/Q],[0,1]], with x = 1/a_sum.
            x, shift = Q(1, a_sum), Q(1, scale)
            right = x / (1 - shift + x)
            assert right == (1 - right) * x + right * shift
            assert 1 / right == 1 + (1 - shift) * a_sum
        for a in masks:
            subtotal = [5 * a.bit_count() - (t & a).bit_count() for t in masks]
            h = {1 - (5 * a.bit_count() % 2)}
            for j in range(1, ell):
                h |= {x + (1 << j) for x in h}
            side = {4 * ell * scale + x for x in h}
            main = [(1 + z[t]) * scale - subtotal[t] for t in masks]
            for w in range(b + 1):
                c = (1 + 5 * b + 4 * ell - w) * scale
                for s in masks:
                    assert any(z[t] == 5 * b - w for t in choices[s]) == (
                        s.bit_count() >= w)
                    want = {c - main[t] for t in choices[s]}
                    assert bool(want & side) == any(
                        t.bit_count() == w and (t & a).bit_count() % 2
                        for t in choices[s])
                    layers += 1
    assert cases == 166 * 16
    return cases, layers


def pair(p, off, q, row, col):
    """Compute a strictly mixed outcome from the two indifference equations."""
    assert p[row] > off[row] < q[row] and p[col] < off[col] > q[col]
    r = (off[col] - q[col]) / (2 * off[col] - p[col] - q[col])
    s = (q[row] - off[row]) / (p[row] + q[row] - 2 * off[row])
    weights = (r * s, r * (1 - s) + (1 - r) * s, (1 - r) * (1 - s))
    return tuple(sum(x * y for x, y in zip(weights, entry))
                 for entry in zip(p, off, q))


def check_quadrants(k):
    """Separate all laws, including vertices, on a denominator-four grid."""
    t = Q(1, 16)

    def side(a, b):
        return (a, b, 1 - a - b) + (Q(0),) * (k - 3)

    top, left = side(2 * t, t), side(t, 2 * t)
    quadrants = [side((2 + Q(x, 12)) * t, (2 + Q(y, 4)) * t)
                 for x, y in [(-3, -1), (-1, 1), (1, -1), (3, 1)]]
    pure = set()
    mixed = {}
    for p in laws(k, 4, 4):
        num = 0
        for q in quadrants:
            table = ((p, top), (left, q))
            for i, j in product((0, 1), repeat=2):
                law = table[i][j]
                if law[0] > table[1-i][j][0] and law[1] > table[i][1-j][1]:
                    assert law[0] > 0
                    pure.add(law[0])
            s = (q[0] - 2 * t) / (p[0] - t + q[0] - 2 * t)
            r = (q[1] - 2 * t) / (p[1] - t + q[1] - 2 * t)
            if 0 < s < 1 and 0 < r < 1:
                num += 1
                weights = (r * s, r * (1-s), (1-r) * s, (1-r) * (1-s))
                out = tuple(sum(x * y for x, y in zip(weights, entry))
                            for entry in zip(p, top, left, q))
                assert out[0] == s * t + (1 - s) * q[0] > 0
                assert out[1] == r * t + (1 - r) * q[1]
                assert out not in mixed
                mixed[out] = q
        assert num == 1
    assert not pure & {out[0] for out in mixed}
    assert len({(out[0], q) for out, q in mixed.items()}) == len(
        {out[0] for out in mixed})
    return len(mixed)


def check_tuples(k):
    """Use x=0, i=1 and two ordered inputs with denominator three."""
    pure = [tuple(Q(i == j) for i in range(k)) for j in range(k)]
    values = [p for p in laws(k, 3, 3) if p[0]]
    for j in range(2, k):
        for n in count(2):
            c = Q(1, n)
            new = [pair(p, pure[j], (c, 1 - c) + (Q(0),) * (k - 2), 0, j)
                   for p in values]
            for p, q in zip(values, new):
                assert q[0] == c * p[0] / (p[0] + c) > 0
                assert q[1] == ((c * p[1] + (1 - p[j]) * p[0] * (1 - c))
                                / ((2 - p[j]) * (p[0] + c))) > 0
            triples = {(p[j], p[0], p[1]) for p in values}
            if len({q[1] for q in new}) == len(triples):
                values = new
                break
    assert len({q[1] for q in values}) == len(values)
    sums = [Q(0)]
    for _ in range(2):
        for n in count(2):
            t = Q(1, n)
            if t >= min(q[1] for q in values):
                continue
            off = (1 - t, t) + (Q(0),) * (k - 2)
            new = [pair(p, off, pure[1], 1, 0) for p in values]
            for p, q in zip(values, new):
                assert 1 / q[1] == 1 + (1 - t) ** 2 / (p[1] - t ** 2)
            codes = [s + 1 / q[1] for s, q in product(sums, new)]
            if len(set(codes)) == len(codes):
                sums = codes
                break
    assert len(sums) == len(values) ** 2
    return len(sums)


def check_excess():
    """Certify the decimal enclosures in the joint-cost bound by integer powers."""
    t = Q("2.6795")
    lo, hi = Q("6.40633"), Q("6.40634")
    lower, upper = Q("2.88875"), Q("2.88877")

    def below_power(x, exponent):
        return x.numerator**exponent.denominator < (
            x.denominator**exponent.denominator << exponent.numerator)

    assert below_power(lo, t) and not below_power(hi, t)
    assert not below_power(1 + lo, lower) and below_power(1 + hi, upper)
    p, q = Q("0.864980"), Q("0.864981")
    assert p < lo/(1+lo) < hi/(1+hi) < q
    assert (4+t)*p > 2*upper and (4+t)*(1-p) < 1
    assert lower/(1+t/4)**2 > Q("1.0359")
    assert 8*q/(4+t) < Q("1.0360")


if __name__ == "__main__":
    check_excess()
    print("Sharp joint-cost factor between 1.0359 and 1.0360.")
    print("Clipped input tables:", check_gate())
    functions, layers = check_codes()
    print("Monotone function and input pairs:", functions)
    print("Count and parity cases:", layers)
    print("Mixed input codes:", sum(check_quadrants(k) for k in range(3, 6)))
    print("Distinct ordered codes:", sum(check_tuples(k) for k in range(3, 6)))
