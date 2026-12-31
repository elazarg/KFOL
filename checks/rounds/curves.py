"""Exact tests for changing menus, transfer balances and the cubic example.

The scaled chart drops the common offset and factor in the first two
shares. These operations preserve all best replies. The 3 by 3 tests use
polytope vertices, including supports with an unused action tied for best.
"""

from fractions import Fraction as F
from itertools import product

from algebraic import Step, law, stage
from finite_laws import finite_rectangle, finite_table


def check_transitions():
    center = F(2, 5)
    h = F(1, 100)
    b = center-2*h
    f = Step(b, h, 3*h)
    partner = Step(F(1, 3)+2*h, -h, -3*h)
    count = 0
    for i in range(-10, 11):
        x = center+i*h/500
        initial = law(x, F(1, 3))
        for j in range(-10, 11):
            m = 1+F(j, 500)
            tau = 2*h*(m-1)
            r = F(j, 8)
            delta = 3*h*h*r/(1-2*h*r)
            translate = Step(b, h, 3*h*m)
            for left, right, expected in [
                (translate, Step(translate.end, -m*h, -3*h), x+tau),
                (f, Step(f.end, -h, -3*h*m), m*x+(1-m)*(b+3*h)),
                (f, Step(f.end+delta, -h, -3*h),
                 b+delta+(x-b)*(1-2*h*r)/(1+r*(x-center)))
            ]:
                mid = stage(initial, left, partner, 1)
                out = stage(mid, right, partner.inverse(), 1)
                assert out == law(expected, F(1, 3))
                count += 2
    return count


def side(a, b):
    """Compare b with c(a) by squaring two nonnegative ratios."""
    assert a > 0 and 0 < b < 1
    gap = a*(2*a+1)*b*b - (a+2)*(1-b)**2
    return (gap > 0) - (gap < 0)


def check_regions():
    # Sample the two independent rational parameters of the two parabolas.
    count = equalities = 0
    for sign in (1, -1):
        scale = F(1, 2)+F(sign, 100)
        first = F(1)+F(sign, 20)
        for i, j in product(range(17), repeat=2):
            a, b = 1-F(i, 5000), 1-F(j, 5000)
            u, v = a*a, (2*b*b-1)/(2-b*b)
            f, g = 1-scale*a, scale/b
            r, s = first, first+F(1, 200)
            assert (s < v and s < u) if sign < 0 else (u < r and v < r)
            if u == v:
                # Left is optimal up to this row mixture. The upper end
                # of the mixing interval gives the curve, the lower gives g.
                p = g/(g+1-f)
                assert 0 < p < 1 and p*f+(1-p)*g == p
                assert side(u, p) == 0 and side(u, g) == sign
                equalities += 1
            else:
                seen = finite_table(((u, f), (r, F(1))), ((v, g), (s, F(0))))
                assert all(side(x, y) == sign for x, y in seen)
                assert len(seen) == 1
                if u < v:
                    assert seen == {(v, g)}
            count += 1
    assert equalities
    return count


def threshold(x):
    return 3*(x-2)/(x-1)


def keep(x):
    return 3*x/(x+2)


def check_ternary():
    # When either bound fails there is no action-two outcome. On the
    # two exact bounds, the mixed support yields exactly one extra law.
    count = 0
    for ix, iy in product(range(-3, 4), repeat=2):
        a, b = 4+F(ix, 20), 4+F(iy, 20)
        default = {(a, b), (F(5), F(5)), (5*a/(a+4), 5*b/(b+4))}
        assert all(x+y > 4 for x, y in default)
        for u, v in [(0, 0), (-1, 0), (0, -1), (-1, -1), (-1, 1), (1, -1)]:
            c, d = threshold(a)+F(u, 20), threshold(b)+F(v, 20)
            table = [[(a, b), (0, 2), (0, 1)],
                     [(2, 0), (c, d), (0, 3)],
                     [(1, 0), (3, 0), (5, 5)]]
            seen = finite_rectangle(table)
            assert set(seen.values()) == (default if u or v else default | {(keep(a), keep(b))})
            for (p, q), (x, y) in seen.items():
                if p[1] or q[1]:
                    assert 0 < p[0] < 1 and 0 < q[0] < 1 and p[2] == q[2] == 0
                    assert not u and not v and (x, y) == (keep(a), keep(b))
            count += 1
    return count


def blocks(x, y, u, v):
    """Three equations for the parabola on the cube. Try false copies too."""
    d, delta = F(1, 24), F(1, 100)
    e = d/24
    mu = eps = d*delta/16
    t = (1+x)/8
    h = mu*(t-F(1, 2))
    L = -h/t
    assert mu <= L <= 3*mu
    # Row zero, three blocks of fixed mass d, central row.
    row = [t]
    for index in range(3):
        part = [e, e*x, e*y, F(0), F(0)]
        if index == 0:
            part[3:] = [e*y, e*(1-y)]
        row.extend(part+[d-sum(part)])
    row.append(1-t-3*d)
    # Column zero, the three balance columns, J including its filler.
    col = [t, d, d, d, e, e*u, e*v, 1-t-3*d-e*(1+u+v)]
    assert sum(row) == sum(col) == 1 and min(*row, *col) >= 0
    tr = [[F(0)]*len(col) for _ in row]
    tr[0][0] = -L
    # In row block order these have expectations eps e² times
    # x-u, y-v, x*u-y against the shared slots.
    tr[2][4], tr[1][5] = eps, -eps
    tr[9][4], tr[7][6] = eps, -eps
    tr[14][5], tr[15][4] = eps, -eps
    for k in range(3):
        for i in range(1+6*k, 7+6*k):
            tr[i][1+k] = (h-sum(w*p for w, p in zip(col, tr[i])))/d
    for j in range(4, len(col)):
        tr[-1][j] = (h-sum(w*p[j] for w, p in zip(row, tr)))/row[-1]
    assert max(abs(tij) for r in tr for tij in r) <= delta
    rows = [sum(w*a for w, a in zip(col, r)) for r in tr]
    cols = [sum(w*a for w, a in zip(row, c)) for c in zip(*tr)]
    gaps = x-u, y-v, x*u-y
    assert all(d*(h-cols[i+1]) == eps*e*e*g for i, g in enumerate(gaps))
    assert (set(rows+cols) == {h}) == (x == u and y == v and x*x == y)
    if not any(gaps):
        passive = [F(0)]*len(row)
        passive[4] = delta/2
        pa = F(1, 4)+h
        pc = sum(w*z for w, z in zip(row, passive))
        assert pc == y*e*delta/2
        # The active payoffs, including their guard deviations.
        assert pa == F(1, 4)+mu*(col[0]-F(1, 2))
        assert 1-pa-pc == F(3, 4)-pc-mu*(row[0]-F(1, 2))
        return 1
    return 0


def check_blocks():
    xs = [F(i, 4) for i in range(5)]
    ys = sorted(set(xs + [x*x for x in xs]))
    valid = sum(blocks(*a) for a in product(xs, ys, xs, ys))
    assert valid == len(xs)
    return (len(xs)*len(ys))**2


if __name__ == "__main__":
    print(f"{check_transitions()} binary stages for the changes of coordinates.")
    print(f"{check_regions()} selections on the two sides of the curve.")
    print(f"{check_ternary()} ternary tables at and across the two bounds.")
    print(f"{check_blocks()} transfer systems, including inconsistent announcements.")
