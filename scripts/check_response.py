"""Check Kerr-AdS pressure derivatives independently in dimensional variables.

Usage from the repository root with Python 3.10 or newer
    python scripts/check_response.py
    python scripts/check_response.py --out .work/response.json
    python scripts/check_response.py --compare docs/evidence/response.json

Use Taylor coefficients in the rational numbers, solve dS = dJ_i = 0 by
linear algebra, and separately compute second derivatives at fixed ADM mass.
All input formulas are from B. P. Dolan, arXiv:1308.5403v2, Eqs. (7), (10),
(11), (13), (15), (16) and (19). No project code or data enter the calculation.
The checks cover a finite test set. They do not constitute a general proof.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as Q
import json
from math import prod
from pathlib import Path
from random import Random


SEED = 13085403


def check(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


class Jet:
    """Coefficients of v + d t + c t^2 modulo t^3."""

    __slots__ = ("v", "d", "c")

    def __init__(self, value, direction=0, coefficient=0):
        self.v, self.d, self.c = Q(value), Q(direction), Q(coefficient)

    @staticmethod
    def make(value):
        return value if isinstance(value, Jet) else Jet(value)

    def __add__(self, other):
        o = self.make(other)
        return Jet(self.v + o.v, self.d + o.d, self.c + o.c)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, -self.d, -self.c)

    def __sub__(self, other):
        return self + -self.make(other)

    def __rsub__(self, other):
        return self.make(other) + -self

    def __mul__(self, other):
        o = self.make(other)
        return Jet(
            self.v * o.v,
            self.v * o.d + self.d * o.v,
            self.v * o.c + self.d * o.d + self.c * o.v,
        )

    __rmul__ = __mul__

    def inv(self):
        return Jet(
            1 / self.v,
            -self.d / self.v**2,
            (self.d**2 - self.v * self.c) / self.v**3,
        )

    def __truediv__(self, other):
        return self * self.make(other).inv()

    def __rtruediv__(self, other):
        return self.make(other) * self.inv()

    def __pow__(self, n: int):
        if n < 0:
            return self.inv() ** (-n)
        return prod([self] * n, start=Jet(1))


def charges(D, R, A, lam):
    """Return 4S/omega, each 8 pi J_i/omega, 16 pi M/omega and 16 pi p."""
    eps = int(D % 2 == 0)
    check(len(A) == (D - 1) // 2, "Number of rotation axes")
    factors = prod(R**2 + a**2 for a in A)
    Xi = [1 - lam * a**2 for a in A]
    X = prod(Xi)
    H = (1 + lam * R**2) * factors / R ** (2 - eps)
    # H equals twice Dolan's metric mass parameter.
    S = factors / (R ** (1 - eps) * X)
    J = [H * a / (u * X) for a, u in zip(A, Xi)]
    M = H * (D - 2 + 2 * lam * sum(a**2 / u for a, u in zip(A, Xi))) / X
    p = (D - 1) * (D - 2) * lam
    return [S, *J, M, p]


def symmetric_six(D, R, A, lam):
    """Use Q = a_1^2 + a_2^2 and C = a_1^2 a_2^2 to avoid irrational spins.

    The two angular constraints are the sum and product of squared, scaled
    angular momenta. Their Jacobian with respect to the individual momenta
    is nonzero whenever neither momentum vanishes and the squares differ.
    The three test states all lie in that domain.
    """
    check(D == 6 and len(A) == 2, "Six-dimensional symmetric coordinates")
    q, c = A
    F = R**4 + q * R**2 + c
    X = 1 - lam * q + lam**2 * c
    H = (1 + lam * R**2) * F / R
    S = F / X
    J2 = H**2 * (q - 4 * lam * c + lam**2 * q * c) / X**4
    Jprod = H**4 * c / X**6
    M = H * (4 + 2 * lam * (q - 2 * lam * c) / X) / X
    return [S, J2, Jprod, M, 20 * lam]


def solve(columns, rhs):
    """Solve a square system by exact row reduction, checking each pivot."""
    n = len(rhs)
    check(len(columns) == n and all(len(c) == n for c in columns), "Matrix size")
    aug = [list(row) + [b] for row, b in zip(zip(*columns), rhs)]
    for j in range(n):
        k = next((k for k in range(j, n) if aug[k][j]), None)
        check(k is not None, "Singular fixed-charge Jacobian")
        aug[j], aug[k] = aug[k], aug[j]
        pivot = aug[j][j]
        aug[j] = [a / pivot for a in aug[j]]
        for i in range(n):
            if i != j:
                factor = aug[i][j]
                aug[i] = [a - factor * b for a, b in zip(aug[i], aug[j])]
    return [row[-1] for row in aug]


def response(law, D, r, a):
    """Solve for dR/dlambda and the spin velocities at lambda = 0."""
    point = [r, *a, Q(0)]
    size = len(point)

    def direction(vector):
        R, *A, lam = [Jet(u, v) for u, v in zip(point, vector, strict=True)]
        return law(D, R, A, lam)

    basis = [direction([int(i == j) for i in range(size)]) for j in range(size)]
    cols = [[o.d for o in col[:-2]] for col in basis]
    velocity = solve(cols[:-1], [-x for x in cols[-1]])
    S, *J, M, p = direction([*velocity, 1])
    check(S.d == 0 and all(o.d == 0 for o in J), "Fixed charge residual")
    return direction, basis, velocity, S, J, M, M.d / p.d


def check_state(D, r, a, rng):
    n, m = D - 3, D - 2
    y = [u / r for u in a]
    tau = n - 2 * sum(t**2 / (1 + t**2) for t in y)
    direction, basis, velocity, S, J, M, V = response(charges, D, r, a)
    check(S.v == M.v * r / m, "Flat entropy")
    check([o.v for o in J] == [M.v * u / m for u in a], "Flat angular momenta")
    check((D - 1) * V == S.v * r * (1 + sum(t**2 for t in y) / m), "Volume")
    check(velocity[0] == r * sum(u**2 for u in a) / m, "Radial response")
    M_r = basis[0][-2].d
    check(M_r == M.v * tau / r, "Radial derivative of the mass")
    if tau <= 0:
        # The rational identities still hold. Exclude these points from the
        # physical entropy test and from the mass-volume violation count.
        return 0, 0, 0

    # In a flat fixed-M chart, S and J_i are positive multiples of r and a_i.
    # For y = a/r and b = grad_y log P, the differential of a = r(y)y
    # sends z to da = r(z - y (b.z)/n). Compare two computations of the
    # second derivative of r along the *straight* line a + t da.
    b = [2 * t / (1 + t**2) for t in y]
    diagonal = [2 * (1 - t**2) / (1 + t**2)**2 for t in y]
    axis = max(range(len(y)), key=lambda i: abs(y[i]))
    axis_vector = [Q(int(j == axis)) for j in range(len(y))]
    mixed_vector = [Q(rng.randint(-3, 3), rng.randint(1, 4)) for _ in y]
    positive_curvature = 0
    for i, z in enumerate((axis_vector, mixed_vector)):
        bz = sum(t * u for t, u in zip(b, z))
        da = [r * (u - t * bz / n) for t, u in zip(y, z)]
        dr = -sum(u * col[-2].d for u, col in zip(da, basis[1:-1])) / M_r
        mass = direction([dr, *da, 0])[-2]
        check(mass.d == 0, "Fixed mass residual")
        # Solve M_r r'' + d^2 M[(r',da),(r',da)] = 0.
        r_second = -2 * mass.c / M_r
        form = sum(w * u**2 for w, u in zip(diagonal, z)) + bz**2 / n
        check(r_second == -r * form / tau, "Fixed mass entropy Hessian")
        if i == 0 and (n - 2) * y[axis]**2 > n:
            check(r_second > 0, "Large-axis entropy curvature")
            positive_curvature = 1
    margin = (M.v / m)**(n + 2) - ((D - 1) * V)**n
    if margin < 0:
        check(positive_curvature == 1, "Violation without positive curvature")
    return 2, positive_curvature, int(margin < 0)


def triple():
    """Three positive-temperature examples with equal mass and spin norm."""
    mu, q = Q(8000), Q(1536)
    rows = []
    for r, c in zip(map(Q, [3, 4, 5]), map(Q, [10095, 7168, 975])):
        check(q**2 > 4 * c > 0, "Distinct, positive spin squares")
        _, basis, _, S, J, M, V = response(symmetric_six, 6, r, [q, c])
        check(M.v == 4 * mu and S.v == r * mu, "Triple mass and entropy")
        check(J[0].v == mu**2 * q and J[1].v == mu**4 * c, "Triple momenta")
        tau = r * basis[0][-2].d / M.v
        check(tau > 0, "Triple temperature")
        check(5 * V == mu * (r**2 + q / 4), "Triple volume")
        difference = mu**5 - (5 * V)**3
        relation = ">" if difference > 0 else "<" if difference < 0 else "="
        rows.append(dict(r=r, product_a2=c, tau=tau, reduced_V=5 * V, LM_vs_LV=relation))
    check([d["LM_vs_LV"] for d in rows] == [">", "=", "<"], "Triple signs")
    return dict(D=6, mu=mu, sum_a2=q, states=rows)


def evaluate():
    rng = Random(SEED)
    count = hot = directions = positive = violations = 0
    for D in range(4, 17):
        N = (D - 1) // 2
        examples = [
            [Q(0)] * N,
            [Q(8)] + [Q(0)] * (N - 1),
            [Q(-13)] * N,
            [Q(1)] * N,
            [Q(-10)] + [Q(1, 5)] * (N - 1),
        ]
        for j in range(10):
            if j < len(examples):
                r, a = Q(1), examples[j]
            else:
                r = Q(rng.randrange(1, 8), rng.randrange(1, 7))
                a = [Q(rng.randrange(-10, 11), rng.randrange(1, 10)) for _ in range(N)]
            h, p, v = check_state(D, r, a, rng)
            count += 1
            hot += int(h > 0)
            directions += h
            positive += p
            violations += v
    return dict(
        method="Rational Taylor coefficients and a fixed-charge Jacobian solve",
        dimensions=list(range(4, 17)),
        seed=SEED,
        signed_spin_cases=count,
        positive_temperature=hot,
        hessian_directions=directions,
        large_axis_positive_curvature=positive,
        violations_at_positive_temperature=violations,
        additional_symmetric_cases=triple(),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="Save the computed JSON report")
    parser.add_argument("--compare", type=Path, help="Check a previously saved report")
    args = parser.parse_args()
    report = json.dumps(evaluate(), default=str, indent=2) + "\n"
    if args.compare:
        check(json.loads(report) == json.loads(args.compare.read_text(encoding="utf-8")),
              "Stored and computed evidence differ")
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(report, encoding="utf-8", newline="\n")
    print(report, end="")


if __name__ == "__main__":
    main()
