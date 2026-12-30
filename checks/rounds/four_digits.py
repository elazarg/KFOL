"""Check both small-prime cycles in the four-player denominator construction."""

from itertools import product
from math import gcd


def update(v):
    a, b, c, d = v
    p = sum(v)
    x, y = p+a, 2*p-b
    result = d*p, c*p, a*y, p*x
    assert sum(result) == x*y
    return result


def residues(modulus, representatives):
    """The stated congruences include every common unit multiple."""
    return {tuple(u*a % modulus for a in v)
            for v in representatives for u in range(1, modulus)
            if gcd(u, modulus) == 1}


def check_cycle(prime, seed_index, rows):
    """Each row gives the modulus, representatives and local factor to remove."""
    m, representatives, _ = rows[seed_index]
    seed = (9, 3, 2, 3)
    assert tuple(x % m for x in seed) in residues(m, representatives)
    count = 0
    for idx, (m, representatives, factor) in enumerate(rows):
        n, following, _ = rows[(idx+1) % len(rows)]
        target = residues(n, following)
        # To know the quotient modulo n, evaluate the vector modulo n*factor.
        # Enumerate every lift when the current row gives less precision.
        lifts = max(m, n*factor) // m
        assert (lifts*m) % (n*factor) == 0
        for v in residues(m, representatives):
            for lift in product(range(lifts), repeat=4):
                image = update(tuple(x+m*i for x, i in zip(v, lift)))
                assert gcd(prime*factor, *image) == factor
                assert tuple(x//factor % n for x in image) in target
                count += 1
    print(f"Prime {prime}: {count} residue transitions.")


if __name__ == "__main__":
    check_cycle(2, 0, [
        (4, [(1, e, 2, e) for e in (1, 3)], 1),
        (4, [(1, 2, 1, 2)], 2),
        (4, [(2, 1, e, 3) for e in (1, 3)], 1),
    ])
    check_cycle(3, 3, [
        (3, [(1, 0, 1, 2)], 1),
        (3, [(1, 2, 1, 1)], 1),
        (3, [(1, 1, 1, 0)], 1),
        (9, [(0, v, 1, v) for v in (0, 3, 6)], 1),
        (9, [(u, 1, 0, 1-u) for u in (0, 3, 6)], 1),
        (9, [(1, 0, 0, 2)], 3),
    ])
    v = (9, 3, 2, 3)
    for step in range(14):
        image = update(v)
        g = gcd(*image)
        assert g == (1, 2, 3, 1, 2, 1)[step % 6]
        v = tuple(x//g for x in image)
        assert 6*sum(v) >= sum(image)
        assert sum(v)*6**(2**(step+1)-1) >= 17**(2**(step+1))
    print(f"After 14 updates the least common denominator has {sum(v).bit_length()} bits.")
