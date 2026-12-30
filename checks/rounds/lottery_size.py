"""Exact checks of the vertex bound and the Fibonacci denominator growth."""
from fractions import Fraction as F
from itertools import product
from math import ceil, gcd, prod


def stage(table):
    """Return None for a pure equilibrium, otherwise the two mixing probabilities."""
    a, b, c, d = table
    for i, j in product(range(2), repeat=2):
        cell = table[2*i+j]
        if cell[0] >= table[2*(1-i)+j][0] and cell[1] >= table[2*i+1-j][1]:
            return None
    row = (d[1]-c[1]) / (a[1]-b[1]-c[1]+d[1])
    col = (d[0]-b[0]) / (a[0]-b[0]-c[0]+d[0])
    assert 0 < row < 1 and 0 < col < 1
    return row, col


def outcome(table, row, col):
    probs = row*col, row*(1-col), (1-row)*col, (1-row)*(1-col)
    return tuple(sum(p*x for p, x in zip(probs, shares)) for shares in zip(*table))


def check_vertex(m):
    grid = [(F(i, m), F(j, m), F(m-i-j, m))
            for i in range(m+1) for j in range(m+1-i)]
    count = 0
    for table in product(grid, repeat=4):
        mix = stage(table)
        if mix is None:
            continue
        count += 1
        law = outcome(table, *mix)
        for w, share in enumerate(law):
            # Minimum child costs consistent with the inductive bound.
            n = 1 + sum(ceil(1/(1-cell[w]))-1 for cell in table if cell[w] != 1)
            assert (1-share)*(n+1) >= 1
        # Each active payoff has its own determinant bound.
        for w in (0, 1):
            a, b, c, d = (cell[w] for cell in table)
            assert law[w] == (a*d-b*c)/(a-b-c+d)
            assert law[w].denominator <= 2*prod(cell[w].denominator for cell in table)
        assert law[0].denominator*law[1].denominator % law[2].denominator == 0
    print(f"{len(grid)**4} tables, {count} without pure equilibria.")
    assert count > 0


def check_digits(steps):
    a, b, c = F(1, 2), F(0), F(1, 2)
    fib = [0, 1]
    for _ in range(steps+5):
        fib.append(fib[-1]+fib[-2])
    for step in range(1, steps+1):
        P, Q = a.denominator, b.denominator
        A, B = a.numerator, b.numerator
        X, Y = P+A, 2*Q-B
        assert P % Q == 0 and gcd(X, Y) == 1
        side = F(0), F(1), F(0)
        table = ((a, b, c), side, side, (F(1), F(0), F(0)))
        x, y, z = outcome(table, *stage(table))
        assert x == a/(1+a) and y == 1/(2-b)
        assert x.denominator == X and y.denominator == Y
        assert z.numerator == P*(Q-B)-A*Q and z.denominator == X*Y
        a, b, c = z, x, y
        assert a >= F(1, 8) and b >= F(1, 9) and c >= F(1, 2)
        next_x = a.denominator+a.numerator
        next_y = 2*b.denominator-b.numerator
        assert next_y == 2*P+A and next_x == P*Q+next_y*(Q-B)
        assert gcd(next_x, next_y) == 1
        nodes = step+1
        assert 2**fib[nodes] <= a.denominator <= 2**(fib[nodes+4]-3)
        assert a.denominator*max(X, Y) <= 2**(fib[nodes+5]-5)
        if step % 4 == 0:
            print(f"Step {step}, {nodes} simultaneous nodes including the seed,"
                  f" first denominator has {a.denominator.bit_length()} bits.")


if __name__ == "__main__":
    check_vertex(4)
    check_digits(16)
