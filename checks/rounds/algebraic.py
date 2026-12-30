"""Exact calculations for algebraic probabilities from binary choices.

Every stage in a change of coordinates is solved from its three rational
side cells and the incoming law. The partial fractions predict the final
law independently. The checks use rational samples, not root approximations
or claims about an infinite family based on numerical evaluations.
"""

from fractions import Fraction as F
from itertools import product
from math import prod
from typing import NamedTuple

from finite_laws import finite_table, grid


def law(x, y):
    assert x >= 0 and y >= 0 and x + y <= 1
    return x, y, 1-x-y


class Step(NamedTuple):
    pole: F
    k: F
    ell: F

    @property
    def end(self):
        return sum(self)

    def inverse(self):
        return Step(self.end, -self.k, -self.ell)

    def value(self, x):
        d = x-self.pole
        assert d*self.k > 0 and d*self.ell > 0 and abs(self.k) < abs(d) < abs(self.ell)
        return self.end-self.k*self.ell/d


def stage(p, x, g, j):
    """The row player is 0, and the column player is j."""
    assert x.k*g.k < 0

    def side(a, b):
        u = law(a, b)
        assert min(u) > 0
        return (u[0], u[j], u[3-j])

    tr = side(x.pole+x.ell, g.pole+g.k)
    bl = side(x.pole+x.k, g.pole+g.ell)
    br = side(x.end, g.end)
    out = side(x.value(p[0]), g.value(p[j]))
    assert finite_table((p, tr), (bl, br), 0, j) == {out}
    return out


def shear(p, x0, beta, h, pole, s):
    """Six pair stages. The fixed partner alternates between 1 and 2."""
    f = Step(x0-2*h, h, 3*h)
    delta = 3*h*h/(f.pole-pole)
    assert 0 < delta < h/10 and abs(s) < h/100
    shifted = Step(f.end+delta, -h, -3*h+s)
    plain = Step(f.end+delta, -h, -3*h)
    initial = p
    for a, b, j in [(f, shifted, 1), (shifted.inverse(), plain, 2),
                    (plain.inverse(), f.inverse(), 1)]:
        center = beta if j == 1 else 1-beta-x0
        assert abs(p[j]-center) < h
        g = Step(center+2*h, -h, -3*h)
        fixed = p[j]
        p = stage(p, a, g, j)
        p = stage(p, b, g.inverse(), j)
        assert p[j] == fixed
    c = 1-(f.pole-pole)/(3*h)
    d = (f.pole-pole)**2/(3*h)
    assert p[0] == initial[0]
    assert p[1] == initial[1] + s*(c+d/(initial[0]-pole))
    return p


def polynomial(coeffs, x):
    result = 0
    for a in coeffs:
        result = result*x + a
    return result


def check_graph(coeffs, x0=F(1, 3), beta=F(1, 5), h=F(1, 100)):
    degree = len(coeffs) - 1
    poles = [-1-F(i, degree) for i in range(degree)]
    residues = [polynomial(coeffs, p) / prod(p-q for q in poles if q != p)
                for p in poles]
    eps = h / (100*(1+abs(coeffs[0])+sum(map(abs, residues))))
    b = x0-2*h
    scales = [3*h*eps*r/(b-p)**2 for p, r in zip(poles, residues)]
    start = beta + eps*coeffs[0] - sum(s*(1-(b-p)/(3*h)) for p, s in zip(poles, scales))
    assert sum(map(abs, scales)) <= 3*h*h/100
    stages = 0
    for i in range(-10, 11):
        x = x0 + i*h/500
        a = law(x, start)
        for p, s in zip(poles, scales):
            a = shear(a, x0, beta, h, p, s)
            assert abs(a[1]-beta) <= h/50
            stages += 6
        y = beta + eps*polynomial(coeffs, x) / prod(x-p for p in poles)
        assert a == law(x, y)
        assert (y >= beta) == (polynomial(coeffs, x) >= 0)
    return stages


def check_insertion():
    """Top left in the cap, two unilateral exits, positive fallback."""
    points = [tuple(F(x, 5) for x in a) for a in grid(3, 5)]
    old = [p for p in points if min(p[0], p[1]) > 0]
    count = 0
    for target in points:
        cap = [q for q in points if q[2] >= target[2]]
        side = []
        for t in target[:2]:
            side.append([law(u, v) for u in {t, (1+t)/2}
                         for v in {0, min(F(1, 10), 1-u)}])
        got = set()
        for p, q, u, v in product(old, cap, side[0], side[1]):
            result = finite_table((q, (v[1], v[0], v[2])), (u, p))
            assert result == ({p, q} if q[0] >= u[0] and q[1] >= v[0] else {p})
            got.update(result)
            count += 1
        assert got == set(old) | {target}
    return count


def check_sums():
    """The last test accepts weak inequality, including an exact tie."""
    draws = [F(i, 8) for i in range(9)] + [F(4)]
    w = law(0, F(1, 2))
    marker = law(F(1, 3), F(1, 3))
    count = 0
    for a, b in product(draws, repeat=2):
        p = law(F(1, 4)+1/(8+a), F(1, 4))
        q = law(F(1, 4)+1/(8+b), F(1, 4))
        r = law(F(1, 4), F(3, 8))
        out = law(F(1, 4)+1/(16+a+b), F(5, 16))
        assert finite_table((p, r), (r, q)) == {out}
        for n in range(17):
            threshold = F(n, 8)
            u = F(1, 4) + 1/(16+threshold)
            s = law(u+out[1], F(0))
            selected = finite_table((s, s), (out, w), 2, 1)
            final = {p if p[1] > marker[1] else marker for p in selected}
            assert final == ({w, marker} if a+b <= threshold else {w})
            count += 1
    return count


def check_corners():
    """Check all 24 selections including the three additions forced by mixing."""
    count = 0
    for u, v in product([F(i, 10) for i in range(1, 10)], repeat=2):
        if u <= v:
            continue
        for split in (F(1, 5), F(1, 2), F(2, 3)):
            a, b = v*split, v*(1-split)
            r = law(a, b)
            p, q, s, t = law(u, 0), law(0, u), law(v, 0), law(0, v)
            expected = {p, q, s, t, r, law(u*v/(u+v), u*v/(u+v)),
                        law(u*v/(u+b), v*b/(v+b)), law(v*a/(v+a), u*v/(u+a))}
            actual = set()
            for x, y, z, w in product([p, q, r], [p, t], [s, q], [s, t]):
                actual.update(finite_table((x, y), (z, w)))
                count += 1
            assert actual == expected and len(actual) == 8
    return count


if __name__ == "__main__":
    # Coefficients are in descending order. Include sign reversals, a zero
    # residue, a root at the center and a very small second share.
    stages = sum(check_graph([3**n] + [0]*(n-1) + [-1]) for n in range(1, 10))
    stages += check_graph([-2, 0, 1], F(7071067812, 10**10), F(1, 2**20), F(1, 2**25))
    stages += check_graph([4, 0, -1], F(1, 2))
    stages += check_graph([1, -1, -2])
    print(f"{stages} shear stages, {check_insertion()} insertion tables, "
          f"{check_sums()} sum tests and {check_corners()} four-corner selections.")
