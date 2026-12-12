"""Independent exact checks, standard library only.

Run from any directory. Provide a project root or place in scripts/.
The endpoint calculation eliminates the zero-temperature parameter v.
The volume calculation solves the differential constraints in (R,a_i,lambda).
No other project script or Lean artifact is imported.
"""
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import argparse
import json


def check(ok, why):
    if not ok:
        raise ValueError(why)


def sign(x):
    return int(x > 0) - int(x < 0)


def radical_sign(u, v, delta):
    """Sign of u + v sqrt(delta) over the reals, using rational arithmetic."""
    check(delta > 0, "positive discriminant required")
    if not u:
        return sign(v)
    if not v or sign(u) == sign(v):
        return sign(u)
    return sign(u) * sign(u*u - v*v*delta)


def even_sign(k, s):
    """Sign of the squared limiting product minus the volume threshold."""
    # Set A = a + k b. Eliminate b using 1/a + k/b = 1/2.
    # The smaller root a satisfies a^2 - L a + 2A = 0.
    A = s + k + 1
    L = A + 2 - 2*k*k
    delta = L*L - 8*A
    check(s > (k+1)*(2*k+1), "upper endpoint on wrong branch")
    check(radical_sign(L-2, -1, delta) > 0, "a greater than one")
    check(radical_sign(2*A - (k+1)*L, k+1, delta) > 0, "a less than b")
    # Express a^2 b^(2k) as c + d*a by repeated exact multiplication by b.
    c, d = -2*A, L
    for _ in range(2*k):
        c, d = (A*c+2*A*d)/k, ((A-L)*d-c)/k
    c -= (1+s/(2*k+2))**(2*k+1)
    return radical_sign(2*c+d*L, -d, delta)


def brackets(cert, conserved):
    first = cert["dimensions"]
    last = conserved["dimensions"]
    expected = list(range(6, 21))
    check([row["D"] for row in first] == [row["D"] for row in last] == expected,
          "missing or reordered dimensions")
    for horizon, physical in zip(first, last):
        D = horizon["D"]
        n, m = D-3, D-2
        for i, want in enumerate((1, -1)):
            s = Q(horizon["c_single"][i])
            check(s > Q(n+2, n-2), "lower endpoint on wrong branch")
            check(sign((1+s)**2 * m**n - (m+s)**n) == want, "lower total")
            w = Q(physical["first"][i])
            check(0 < w < m, "lower angular endpoint outside (0,m)")
            check(sign((m+(m-1)*w)**2 * (m-w)**(n-2) - m**n) == want,
                  "lower angular endpoint")
            u = Q(physical["last"][i])
            if D % 2:
                check(u == m and physical["upper_exact"], "odd upper endpoint")
            else:
                k = (D-4)//2
                check(not physical["upper_exact"] and w < u < m, "even upper endpoint")
                check(even_sign(k, Q(horizon["upper_total"][i])) == want,
                      "upper total")
                check(even_sign(k, m*u/(m-u)) == want, "upper angular endpoint")
    for i, (lo, hi) in enumerate(cert["D6_ray_t"]):
        for j, t in enumerate(map(Q, (lo, hi))):
            x, y = Q(485, 2)*t, t
            p = x*y
            s = x+y
            check(p < 3+s and t > 0, "ray temperature")
            check(sign(64*(1+s+p)**2 - (4+s)**3) == (-1)**(i+j), "ray bracket")
    for x, want in zip(map(Q, cert["D6_upper_cubic"]), (1, -1)):
        check(even_sign(1, x) == want, "six-dimensional cubic")


class Jet:
    """The value and first derivative of one scalar at the flat point."""

    def __init__(self, value, derivative=0):
        self.y = Q(value)
        self.dy = Q(derivative)

    @staticmethod
    def coerce(x):
        return x if isinstance(x, Jet) else Jet(x)

    def __add__(self, other):
        b = self.coerce(other)
        return Jet(self.y+b.y, self.dy+b.dy)

    __radd__ = __add__

    def __mul__(self, other):
        b = self.coerce(other)
        return Jet(self.y*b.y, self.dy*b.y+self.y*b.dy)

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = self.coerce(other)
        return Jet(self.y/b.y, (self.dy*b.y-self.y*b.dy)/(b.y*b.y))

    def __pow__(self, n):
        return Jet(self.y**n, n*self.y**(n-1)*self.dy if n else 0)


def differential(n, r, a, direction):
    """Calculate partial derivatives using the original charge expressions."""
    count = len(a)
    R = Jet(r, direction[0])
    A = [Jet(x, dx) for x, dx in zip(a, direction[1:-1])]
    lam = Jet(0, direction[-1])
    xi = [1+(-1)*lam*b**2 for b in A]
    H = R**(n-2*count)*prod(R**2+b**2 for b in A)
    K = H/prod(xi)
    area = R*K
    J = [(1+lam*R**2)*K*b/z for b,z in zip(A, xi)]
    M = (1+lam*R**2)*K*(1+2*lam*sum(b**2/z for b,z in zip(A, xi))/(n+1))
    return [x.dy for x in [area, *J, M]]


def solve(rows):
    """Solve A x + f = 0 for a rectangular input [A | f]."""
    size = len(rows)
    for j in range(size):
        pivot = next((i for i in range(j, size) if rows[i][j]), None)
        check(pivot is not None, "singular charge Jacobian")
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [c/rows[j][j] for c in rows[j]]
        for i in range(size):
            if i != j:
                rows[i] = [c-rows[i][j]*d for c,d in zip(rows[i], rows[j])]
    return [-row[-1] for row in rows]


def directional_volume(n, r, a):
    size = len(a)+2
    columns = []
    for j in range(size):
        direction = [int(i == j) for i in range(size)]
        columns.append(differential(n, r, a, direction))
    jac = [list(row) for row in zip(*columns)]
    tangent = [*solve(jac[:-1]), Q(1)]
    out = differential(n, r, a, tangent)
    check(all(c == 0 for c in out[:-1]), "area or momentum drift")
    mu = r**(n-2*len(a))*prod(r*r+b*b for b in a)
    check(out[-1] == mu*(r*r+sum(b*b for b in a)/(n+1)), "volume derivative")
    return out[-1]


def derivatives(cert):
    values = []
    for row in cert["numerical_derivatives"]:
        n = row["D"]-3
        r = Q(row["r"])
        a = [r*Q(j) for j in row["spins"]]
        check(len(a) == (n+2)//2, "number of rotation axes")
        check(0 <= Q(row["relative_error"]) < Q(1, 10**39), "stored numerical error")
        values.append(directional_volume(n, r, a))
    check(len(values) == 4, "number of derivative checks")
    return values


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", type=Path, default=Path(__file__).resolve().parents[1])
    path = parser.parse_args().root/"docs/evidence"
    cert = json.loads((path/"certificates.json").read_text(encoding="utf8"))
    conserved = json.loads((path/"conserved.json").read_text(encoding="utf8"))
    brackets(cert, conserved)
    print("PASS exact transformed endpoints from D=6 to 20, including both ray brackets.")
    values = derivatives(cert)
    print("PASS exact fixed-charge pressure derivatives", [str(x) for x in values])


if __name__ == "__main__":
    main()
