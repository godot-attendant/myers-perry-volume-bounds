"""Offline regression tests for volume.py, requiring only Python 3.10+.

Run python scripts/test_volume.py. The second implementation in
check_inverse.py uses a different quadratic variable for the upper bound.
"""

from fractions import Fraction as Q
from itertools import product
import json
from math import prod
from pathlib import Path
from random import Random
import subprocess
import sys

if __package__:
    from .check_inverse import feasible
    from .volume import decide
else:
    from check_inverse import feasible
    from volume import decide


def check(ok, context):
    if not ok:
        raise AssertionError(context)


def compare(D, mu, q, V, expected=None):
    mu, q, V = map(Q, (mu, q, V))
    row = decide(D, mu, q, V)
    target = feasible(D, mu, q, V)
    check(row["attainable"] == target, ("reference disagreement", D, mu, q, V, row))
    if expected is not None:
        check(target == expected, ("physical control", D, mu, q, V, row))
    if target:
        delta = mu**2 - (V/mu)**(D-3)
        order = "L_M > L_V" if delta > 0 else "L_M < L_V" if delta < 0 else "L_M = L_V"
        check(row["ordering"] == order, ("ordering", row))
    else:
        check("ordering" not in row, ("ordering on unattainable input", row))
    return row


def cli_tests():
    program = Path(__file__).with_name("volume.py")

    def run(D, mu, q, V):
        return subprocess.run([sys.executable, "-B", str(program), "--dimension", str(D),
                               "--mu", str(mu), "--spin2", str(q), "--volume", str(V)],
                              capture_output=True, text=True, encoding="utf8")

    cases = [
        (8000, 1536, 3144000, True, "interior"),
        (8000, 1536, 3200000, True, "interior"),
        (8000, 1536, 3272000, True, "interior"),
        (1, "3.84", "393/400", True, "interior"),
        (1, "96/25", 1, True, "interior"),
        (8, 0, 32, True, "static"),
        (8, 0, 31, False, "static_mismatch"),
        (8, 0, 0, False, "radius"),
        (6, 2, 15, True, "interior"),  # r = sqrt(2)
        (4, 2, 6, True, "balanced"),
        (16, 6, 40, False, "extremal"),
        (65, 64, 1105, True, "one_spin"),
    ]
    for mu, q, V, ok, case in cases:
        proc = run(6, mu, q, V)
        check(proc.returncode == 0, proc.stderr)
        row = json.loads(proc.stdout)
        check(row == compare(6, mu, q, V, ok) and row["case"] == case, row)
    bad = [(5,1,1,1), (6,0,1,1), (6,1,-1,1), (6,1,1,"1/0"), (6,1,1,"NaN")]
    for values in bad:
        proc = run(*values)
        check(proc.returncode == 2 and not proc.stdout and "Traceback" not in proc.stderr, values)
    return {"valid_inputs": len(cases), "invalid_inputs": len(bad)}


def endpoint_tests():
    cases = 0
    eps = Q(1, 10**60)
    for D in range(6, 21):
        n = D-3
        k = n//2
        N = k+1
        h = N - Q(n, 2)

        def at_unit_radius(s, P, valid, expected_case):
            row = compare(D, P, s, P*(1+s/(n+1)), valid)
            check(row["case"] == expected_case, (expected_case, row))

        # s = 1. Both the single-spin minimum and balanced maximum are included.
        top = (1+Q(1, N))**N
        controls = [(2-eps, False, "below_minimum"), (2, True, "one_spin"),
                    (top-eps, True, "interior"), (top, True, "balanced"),
                    (top+eps, False, "above_maximum")]
        for P, ok, label in controls:
            at_unit_radius(Q(1), P, ok, label)
            cases += 1

        # Include the branch switch b = N/h, where the discriminant vanishes.
        for add in (Q(0), Q(1, 10**30), Q(1, 3), Q(10**6)):
            b = N/h + add
            a = 1/(h-k/b)
            s = a+k*b-N
            top = a*b**k
            for P, ok, label in ((top-eps, True, "interior"), (top, False, "extremal"),
                                 (top+eps, False, "above_supremum")):
                at_unit_radius(s, P, ok, label)
                cases += 1
    return cases


def shared_volume():
    """A T=0 split can share all three input quantities with a T>0 split."""
    R = Q(3)
    temperatures = []
    for a2 in ((3, 5, 21), (1, 15, 13)):
        mu = prod(R+x for x in a2)/R
        q = sum(a2)
        V = mu*(R+Q(q, 5))
        check((mu, q, V) == (384, 29, Q(16896, 5)), "D=7 charges")
        temperatures.append(4 - 2*sum(x/(R+x) for x in a2))
    check(temperatures == [0, Q(5, 24)], "D=7 temperature factors")
    check(compare(7, mu, q, V, True)["case"] == "interior", "alternative split")
    return list(map(str, temperatures))


def grid_tests():
    """Repeat the dimensional inputs of charges.py, including cold references."""
    trials = warm = cold_feasible = 0
    for D in range(6, 21):
        n = D-3
        N = (D-1)//2
        for r, count, b, c in product(map(Q, ("1","3/4","7/2")), range(1,N+1),
                map(Q, ("0","1/5","1","3","9","22","65","1000")),
                map(Q, ("0","1/100","1/2","1","8"))):
            a2 = [b] + [c]*(count-1) + [Q(0)]*(N-count)
            q = sum(a2)
            mu = r**(n-2*N)*prod(r*r+x for x in a2)
            hot = n > 2*sum(x/(r*r+x) for x in a2)
            V = mu*(r*r+q/(n+1))
            # A cold reference need not exclude a different warm split.
            row = compare(D, mu, q, V, True if hot else None)
            trials += 1
            warm += hot
            cold_feasible += (not hot and row["attainable"])
    check((trials, warm, cold_feasible) == (10320, 10180, 43), "grid changed")
    return {"iterations": trials, "positive_temperature_inputs": warm,
            "remaining_inputs_with_a_warm_alternative": cold_feasible}


def rational_tests():
    rng = Random(732)
    cases = 0
    for D in range(6, 21):
        for _ in range(60):
            R = Q(rng.randrange(-5, 80), rng.randrange(1, 60))
            mu = Q(rng.randrange(1, 10000), rng.randrange(1, 15))
            q = Q(rng.randrange(0, 400), rng.randrange(1, 100))
            compare(D, mu, q, mu*(R+q/(D-2)))
            cases += 1
    return cases


if __name__ == "__main__":
    report = dict(cli=cli_tests(), endpoint_checks=endpoint_tests(),
                  grid=grid_tests(), rational_checks=rational_tests(),
                  shared_volume_heat_factors=shared_volume())
    print(json.dumps(report, indent=2))
