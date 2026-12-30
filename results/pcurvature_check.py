"""Numerical tests for anchor 4 (`Anchors.p_curvature_on_line`). Exact arithmetic, no packages.

    python3 results/pcurvature_check.py

The anchor describes q y' = A y by matrices G_m with

    G_0 = 1,   G_(m+1) = q G_m' - m q' G_m + G_m A,

and says that the p-curvature vanishes when, for almost all primes p, every coefficient of G_p
is p times an element of one finitely generated ring.

1. Recursion: q^m y^(m) = G_m y on truncated power series solutions of random 2 x 2 systems.
2. Divisibility: every coefficient of G_p is divisible by p exactly for the expected primes.
   The systems below have k = Q and G_p over Z. A finitely generated subring of Q lies in Z[1/N]
   for some N, so for p not dividing N the condition is divisibility by p in Z.

Exits with status 1 if any test fails.
"""
import random
import sys
from fractions import Fraction

# Polynomials and truncated power series are lists of coefficients, lowest degree first.


def add(f, g):
    n = max(len(f), len(g))
    return [(f[i] if i < len(f) else 0) + (g[i] if i < len(g) else 0) for i in range(n)]


def mul(f, g):
    if not f or not g:
        return []
    h = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i + j] += a * b
    return h


def scale(c, f):
    return [c * a for a in f]


def der(f):
    return [i * f[i] for i in range(1, len(f))]


def matrices(q, A, top):
    """G_0, ..., G_top by the recursion of the anchor."""
    n = len(A)
    G = [[[1] if i == j else [] for j in range(n)] for i in range(n)]
    out = [G]
    for m in range(top):
        H = [[None] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                t = add(mul(q, der(G[i][j])), scale(-m, mul(der(q), G[i][j])))
                for k in range(n):
                    t = add(t, mul(G[i][k], A[k][j]))
                H[i][j] = t
        G = H
        out.append(G)
    return out


def solve(q, A, y0, order):
    """Coefficients 0..order of the power series solution of q y' = A y with y(0) = y0."""
    n = len(A)
    y = [[Fraction(c)] for c in y0]
    for d in range(order):
        new = []
        for i in range(n):
            rhs = sum((A[i][j][e] * y[j][d - e] for j in range(n)
                       for e in range(min(d, len(A[i][j]) - 1) + 1)), Fraction(0))
            rhs -= sum((q[e] * (d - e + 1) * y[i][d - e + 1]
                        for e in range(1, min(d, len(q) - 1) + 1)), Fraction(0))
            new.append(rhs / (q[0] * (d + 1)))
        for i in range(n):
            y[i].append(new[i])
    return y


def test_recursion(systems=20, top=4, order=24, seed=1):
    rng = random.Random(seed)
    poly = lambda deg: [rng.randint(-5, 5) for _ in range(deg + 1)]
    compared = 0
    for _ in range(systems):
        q = [rng.choice([-3, -2, -1, 1, 2, 3])] + poly(2)
        A = [[poly(2) for _ in range(2)] for _ in range(2)]
        y = solve(q, A, [rng.randint(1, 5), rng.randint(-5, -1)], order)
        G = matrices(q, A, top)
        for m in range(1, top + 1):
            qm = [1]
            for _ in range(m):
                qm = mul(qm, q)
            for i in range(2):
                dy = y[i]
                for _ in range(m):
                    dy = der(dy)
                left = mul(qm, dy)
                right = []
                for j in range(2):
                    right = add(right, mul(G[m][i][j], y[j]))
                for d in range(order - m + 1):  # the coefficients that truncation leaves exact
                    if left[d] != right[d]:
                        return False, f"differs at m = {m}, row {i}, degree {d}"
                    compared += 1
    return True, f"{systems} random 2 x 2 systems, m <= {top}, {compared} coefficients equal"


PRIMES = [p for p in range(2, 32) if all(p % d for d in range(2, p))]

# name, q, A, primes at which divisibility is expected, algebraic?
EXAMPLES = [
    ("x^(1/2)", [0, 2], [[[1]]], lambda p: p != 2, True),
    ("x^(1/3)", [0, 3], [[[1]]], lambda p: p != 3, True),
    ("x^(1/2) and x^(1/3) together, q = 6x", [0, 6], [[[3], []], [[], [2]]], lambda p: p >= 5, True),
    ("(1 + x)^(1/3)", [3, 3], [[[1]]], lambda p: p != 3, True),
    ("log x, as a system with 1", [0, 1], [[[], [1]], [[], []]], lambda p: False, False),
    ("exp x", [1], [[[1]]], lambda p: False, False),
]


def test_divisibility():
    ok = True
    for name, q, A, expected, algebraic in EXAMPLES:
        G = matrices(q, A, max(PRIMES))
        holds = [p for p in PRIMES if all(c % p == 0 for row in G[p] for f in row for c in f)]
        good = holds == [p for p in PRIMES if expected(p)]
        ok &= good
        fails = [p for p in PRIMES if p not in holds]
        kind = "algebraic" if algebraic else "transcendental"
        print(f"  {'ok  ' if good else 'FAIL'} {name} ({kind})")
        print(f"         divisible at {holds or 'no p'}, not at {fails or 'any p'}")
    return ok


if __name__ == "__main__":
    ok, message = test_recursion()
    print("recursion q^m y^(m) = G_m y:", "ok," if ok else "FAIL,", message)
    print("divisibility of G_p by p, primes up to 31:")
    ok &= test_divisibility()
    print("all tests passed" if ok else "SOME TEST FAILED")
    sys.exit(0 if ok else 1)
