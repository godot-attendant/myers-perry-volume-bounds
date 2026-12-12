"""Exact independent checks for the volume inverse criterion.

Run python scripts/check_inverse.py to compute a report, with optional
--out FILE to save it or --compare FILE to check a previous report.
All algebra uses rational numbers, including the sign of the quadratic
irrational in the product supremum. No project code or data are imported.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as Q
import json
from math import prod
from pathlib import Path
from random import Random


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sign(value):
    return int(value > 0) - int(value < 0)


def quadratic_sign(a, b, discriminant):
    """Sign of a + b sqrt(discriminant), determined exactly."""
    check(discriminant >= 0, "Nonreal quadratic expression")
    if discriminant == 0 or b == 0:
        return sign(a)
    if a == 0 or sign(a) == sign(b):
        return sign(b)
    return sign(a) * sign(a * a - b * b * discriminant)


def cap_comparison(k, h, s, P):
    """Return whether P satisfies the upper constraint at total s."""
    N = k + 1
    if h * (s + N) < N**2:
        return P <= (1 + s / N)**N
    # v + 1/v = rho. Use v^2 = rho v - 1 and the larger real root.
    rho = (h * (s + N) - k**2 - 1) / k
    check(rho >= 2, "Ratio smaller than one")
    # The cap is (k + v)^N / (h^N v). Subtract the target by reducing
    # (k + v)^N - h^N v P to an affine expression A + B v.
    A, B = Q(1), Q(0)
    for _ in range(N):
        A, B = k * A - B, A + (k + rho) * B
    B -= h**N * P
    return quadratic_sign(2 * A + rho * B, B, rho**2 - 4) > 0


def feasible(D, mu, q, volume):
    """Decide a proposed reduced volume at fixed reduced mass and sum a_i^2."""
    n, k = D - 3, (D - 3) // 2
    check(D >= 6 and mu > 0 and q >= 0, "Input domain")
    r2 = volume / mu - q / (n + 1)
    if r2 <= 0:
        return False
    s = q / r2
    P2 = mu**2 / r2**n
    if P2 < (1 + s)**2:
        return False
    N = k + 1
    h = N - Q(n, 2)
    if h * (s + N) < N**2:
        return P2 <= (1 + s / N)**(2 * N)
    # Avoid extracting r. Compare the square of the product with the
    # square of the cap, reduced in the same real quadratic extension.
    rho = (h * (s + N) - k**2 - 1) / k
    A, B = Q(1), Q(0)
    for _ in range(2 * N):
        A, B = k * A - B, A + (k + rho) * B
    # Subtract h^(2N) v^2 P^2, with v^2 = rho v - 1.
    A += h**(2 * N) * P2
    B -= rho * h**(2 * N) * P2
    return quadratic_sign(2 * A + rho * B, B, rho**2 - 4) > 0


def six_physical(mu, q, r):
    """Direct D=6 reconstruction from the horizon equation."""
    c = mu * r - r**4 - q * r**2
    real = 0 <= 4 * c <= q**2
    hot = 3 * r**4 + q * r**2 > c
    return real and hot


def direct_six():
    trials = accepted = 0
    for q in map(Q, (0, 1, 2, 5, 6, 7, 15, 30, 56, 64, 1536, 2000)):
        for r in (Q(1, 4), Q(1, 2), Q(1), Q(3), Q(4), Q(5), Q(7, 2), Q(20)):
            mu_horizon = r**3 + q * r
            mu_equal = mu_horizon + q**2 / (4 * r)
            mu_cold = 4 * r**3 + 2 * q * r
            for mu in (Q(1), Q(57), Q(65), Q(8000),
                       *[m + d for m in (mu_horizon, mu_equal, mu_cold)
                         for d in (Q(-1, 1000), Q(0), Q(1, 1000))]):
                if mu <= 0:
                    continue
                want = six_physical(mu, q, r)
                got = feasible(6, mu, q, mu * (r**2 + q / 4))
                check(want == got, "D=6 horizon reconstruction")
                trials += 1
                accepted += int(got)
    return dict(cases=trials, realizable=accepted)


def at_boundary():
    edges = approaching = 0
    for D in range(6, 18):
        n, k = D - 3, (D - 3) // 2
        N = k + 1
        h = N - Q(n, 2)
        for v in (Q(1), Q(10001, 10000), Q(11, 10), Q(2), Q(25), Q(1000)):
            b = (k + v) / h
            a = b / v
            s = a + k * b - N
            P = a * b**k
            check(1 / a + k / b == h, "Extremal reciprocal sum")
            check(not cap_comparison(k, h, s, P), "Cap equality must be excluded")
            check(not feasible(D, P, s, P * (1 + s / (n + 1))), "Cold target")
            edges += 1
            for d in (Q(1, 10), Q(1, 10**10)):
                eps = (a - 1) * d / k
                small = a - k * eps
                large = b + eps
                Pnear = small * large**k
                check(1 < small and 1 / small + k / large > h, "Admissible approach")
                check(1 + s <= Pnear < P, "Approximating product")
                check(cap_comparison(k, h, s, Pnear), "Cap interior")
                check(feasible(D, Pnear, s, Pnear * (1 + s / (n + 1))), "Warm target")
                approaching += 1
    return dict(excluded_cold=edges, admissible_perturbations=approaching)


def radial_intervals():
    rng = Random(173)
    cases = warm = rows = 0
    for D in range(6, 18):
        n, k = D - 3, (D - 3) // 2
        h = k + 1 - Q(n, 2)
        for j in range(30):
            x = [Q(rng.randrange(0, 400), rng.randrange(1, 90)) for _ in range(k + 1)]
            if j % 3 == 0:
                x[0] = Q(0)
            if j % 5 == 0:
                x[1:] = [Q(0)] * k
            if j == 0:
                x = [Q(0)] * (k + 1)
            mu, q = prod(1 + u for u in x), sum(x)
            hot = sum(1 / (1 + u) for u in x) > h
            if hot:
                check(feasible(D, mu, q, mu * (1 + q / (n + 1))), "Given warm state")
                warm += 1
            spans = 0
            previous = False
            for j2 in range(-2, 59):
                r2 = Q(j2, 10)
                present = feasible(D, mu, q, mu * (r2 + q / (n + 1)))
                if present and not previous:
                    spans += 1
                if r2 >= 1:
                    # Outer-root scaling gives sufficiency whenever the
                    # single-axis lower product bound is met.
                    if hot:
                        check(present == (mu**2 >= r2**n * (1 + q / r2)**2),
                              "Monotonicity above a realized radius")
                previous = present
                cases += 1
            check(spans <= 1, "Disconnected radius range")
            rows += 1
    return dict(rows=rows, warm_reference_states=warm, candidate_volumes=cases)


def small_radius():
    count = 0
    for D in range(7, 18, 2):
        n = D - 3
        k = n // 2
        for q in (Q(k), Q(k + 1), Q(3 * k)):
            for t in (Q(10), Q(1000), Q(10**8)):
                check(feasible(D, Q(1), q, t**(-2) + q / (n + 1)), "Odd-D small radius")
                count += 1
    return dict(odd_dimension_candidates=count)


def evaluate():
    return dict(
        method="Rational arithmetic and exact signs in a quadratic extension",
        dimensional_six=direct_six(),
        boundary=at_boundary(),
        intervals=radial_intervals(),
        small_radius=small_radius(),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--compare", type=Path)
    args = parser.parse_args()
    report = evaluate()
    if args.compare:
        check(report == json.loads(args.compare.read_text(encoding="utf-8")), "Evidence mismatch")
    text = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")


if __name__ == "__main__":
    main()
