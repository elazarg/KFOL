"""Exact check of the missing-point experiment in section 9 of observation.tex.

Run with Python 3. Optional arguments are the component shares in 36ths.
Use e.g. "python3 checks/rounds/missing_point.py 12 12 12".
"""
from fractions import Fraction
from itertools import product
import sys


def breakpoints(stay_gain, leave_gain):
    """Opponent's stay probabilities at either endpoint or indifference."""
    points = {Fraction(0), Fraction(1)}
    if stay_gain != leave_gain:
        root = Fraction(-leave_gain, stay_gain - leave_gain)
        if 0 < root < 1:
            points.add(root)
    return points


def best(probability, gain):
    """Both actions with positive weight must be best responses."""
    return (probability == 0 or gain >= 0) and (probability == 1 or gain <= 0)


def equilibria(law):
    """All vertices of the mixed Nash support rectangles, in exact arithmetic.

    The row player's gain for staying depends only on the column mixture,
    and conversely. The intersections of best responses are unions of
    rectangles whose vertices occur at indifference or pure play. The
    output coordinates are bilinear and attain their extrema at vertices.
    """
    if len(law) != 3 or sum(law) != 36 or min(law) < 0:
        raise ValueError("Supply three nonnegative integers summing to 36.")
    leave_a, leave_b, both = (12, 13, 11), (13, 12, 11), (18, 18, 0)
    row = (law[0] - leave_a[0], leave_b[0] - both[0])
    col = (law[1] - leave_b[1], leave_a[1] - both[1])
    for x, y in product(sorted(breakpoints(*col)), sorted(breakpoints(*row))):
        if not best(x, y * row[0] + (1 - y) * row[1]):
            continue
        if not best(y, x * col[0] + (1 - x) * col[1]):
            continue
        weights = (x*y, (1-x)*y, x*(1-y), (1-x)*(1-y))
        shares = tuple(sum(w*v for w, v in zip(weights, entries))
                       for entries in zip(law, leave_a, leave_b, both))
        yield x, y, shares


def possible(law, verbose=False):
    choices = list(equilibria(law))
    assert choices
    if verbose:
        for x, y, shares in choices:
            print(f"Stay probabilities ({x}, {y}) give shares",
                  "(" + ", ".join(map(str, shares)) + ") / 36")
    # Every exit pays b strictly positively. A vertex paying c at least
    # 12 with b zero could only be the all-stay cell with law[1] = 0.
    # That cell cannot be an equilibrium because b could take 12.
    assert all(p[1] > 0 for _, _, p in choices)
    return max(p[2] for _, _, p in choices) >= 12


if __name__ == "__main__":
    if len(sys.argv) > 1:
        print("Can b win?", possible(tuple(map(int, sys.argv[1:])), verbose=True))
    else:
        grid = [(a, b, 36-a-b) for a in range(37) for b in range(37-a)]
        passing = [p for p in grid if possible(p)]
        assert passing == [(12, 12, 12)]
        print(len(grid), "component laws checked. The sole passing law is", passing[0], "/ 36.")
