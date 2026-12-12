"""Decide whether a positive-temperature Myers-Perry black hole can have
the specified reduced volume at fixed mass and squared spin norm (D >= 6).

Inputs are exact integers, decimals or fractions, e.g. 3.84 or 96/25.
Write omega for the unit (D-2)-sphere area and use G = 1.
A positive verdict means that at least one spin split has T > 0.
A valid candidate returns JSON and exit status 0 even when unattainable.
Rational output values are strings. Invalid input returns status 2.

Run this example from the project root.
  python scripts/volume.py --dimension 6 --mu 8000 --spin2 1536 --volume 3200000
"""

import argparse
from fractions import Fraction as Q
import json


def rational(value):
    if type(value) not in (int, str, Q):
        raise TypeError("Use an integer, a rational string or Fraction")
    try:
        return Q(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("Expected an integer, decimal or fraction with nonzero denominator") from exc


def sign(x):
    return (x > 0) - (x < 0)


def radical_sign(u, v, delta):
    """Sign of u + v sqrt(delta), squaring only when terms oppose."""
    if delta < 0:
        raise ArithmeticError("Negative discriminant in the extremal branch")
    if not delta or not v:
        return sign(u)
    if not u or sign(u) == sign(v):
        return sign(v)
    return sign(u) * sign(u*u - v*v*delta)


def extremal_gap(k, h, A, product2):
    """Sign of (a b^k)^2 - P^2 at the zero-temperature product supremum.

    Eliminate b from a + k b = A and 1/a + k/b = h. The smaller
    root of a^2 - L a + B = 0 gives a <= b, also at the double root.
    Write a^2 b^(2k) as c + d a in this quadratic extension.
    Each step multiplies by b = (A - a)/k and reduces a^2 to L a - B.
    """
    L = A - (k*k - 1)/h
    B = A/h
    c, d = -B, L
    for _ in range(2*k):
        c, d = (A*c + B*d)/k, ((A-L)*d - c)/k
    return radical_sign(2*(c-product2) + d*L, -d, L*L - 4*B)


def decide(dimension, mu, spin2, volume):
    """Apply MP.Spectrum.volume_iff using squared quantities throughout."""
    if type(dimension) is not int or dimension < 6:
        raise ValueError("dimension must be an integer at least 6")
    mu, q, V = map(rational, (mu, spin2, volume))
    if mu <= 0 or q < 0:
        raise ValueError("mu must be positive and spin2 must be nonnegative")

    n = dimension - 3
    k = n//2
    N = k + 1
    h = N - Q(n, 2)
    R = V/mu - q/(n+1)
    result = dict(dimension=dimension, mu=str(mu), spin2=str(q),
                  reduced_volume=str(V), radius_squared=str(R),
                  positive_temperature_required=True)

    def finish(ok, case, reason):
        result.update(attainable=ok, case=case, reason=reason)
        if ok:
            order = sign(P2 - (1 + s/(n+1))**n)
            result["ordering"] = {-1: "L_M < L_V", 0: "L_M = L_V", 1: "L_M > L_V"}[order]
        return result

    if R <= 0:
        return finish(False, "radius", "The candidate requires a nonpositive squared radius.")
    s = q/R
    P2 = mu**2 / R**n
    A = s + N
    closed = h*A < N**2
    result.update(s=str(s), upper_product_included=closed,
                  upper_product_branch="balanced_maximum" if closed else "extremal_supremum")
    if q == 0:
        if P2 != 1:
            return finish(False, "static_mismatch", "Zero spin requires the horizon product P = 1.")
        return finish(True, "static", "The static positive-temperature state realizes this volume.")
    if P2 < (1+s)**2:
        return finish(False, "below_minimum", "The required product is below the one-spin minimum.")
    if P2 == (1+s)**2:
        return finish(True, "one_spin", "One nonzero spin realizes the product minimum.")

    if closed:
        gap = sign((A/N)**(2*N) - P2)
        if gap < 0:
            return finish(False, "above_maximum", "The required product exceeds the equal-spin maximum.")
        if gap == 0:
            return finish(True, "balanced", "The equal-spin state attains the maximum with T > 0.")
    else:
        gap = extremal_gap(k, h, A, P2)
        if gap < 0:
            return finish(False, "above_supremum", "The required product exceeds the T > 0 supremum.")
        if gap == 0:
            return finish(False, "extremal", "This product is the zero-temperature limit, excluded by T > 0.")
    return finish(True, "interior", "A positive-temperature spin split realizes this interior product.")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dimension", type=int, required=True, help="spacetime dimension D >= 6")
    parser.add_argument("--mu", required=True, help="reduced mass 16 pi M / ((D-2) omega)")
    parser.add_argument("--spin2", required=True, help="Q = sum of a_i^2 = ((D-2)/(2M))^2 sum of J_i^2")
    parser.add_argument("--volume", required=True, help="reduced volume (D-1) V / omega")
    args = parser.parse_args()
    try:
        result = decide(args.dimension, args.mu, args.spin2, args.volume)
    except (TypeError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
