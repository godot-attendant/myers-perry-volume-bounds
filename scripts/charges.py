"""Cross-check the conserved-spin formulation without floating point or Lean.

The dimension sweep starts with exact a_i^2 and r, then evaluates the
horizon expression, the area and the angular contribution to V separately.
Rational enclosures for c and U come from certificates.py.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import prod
import itertools
import json
import argparse

ROOT = Path(__file__).resolve().parents[1]

def verify(cond, explanation):
    if not cond:
        raise ValueError(explanation)

def band(n, s):
    return (n+1)*s/(n+1+s)

def endpoints(n, pair, digits=9):
    a,b=map(Q,pair)
    lo,hi=band(n,a),band(n,b)
    scale=10**digits
    l=(lo*scale).__floor__()
    h=(hi*scale).__ceil__()
    def show(v):
        return f"{v//scale}.{v%scale:0{digits}d}"
    verify(0 < Q(show(l)) <= lo < hi <= Q(show(h)), "transformed endpoint")
    return [show(l),show(h)]

def comparisons_six(r, norm2, cross):
    """Use the elementary symmetric functions of a1^2,a2^2 to allow algebraic spins."""
    r, q, p = map(Q, (r,norm2,cross))
    verify(r>0 and q>=0 and p>=0 and q*q>=4*p, "real a's")
    mu=r**3+q*r+p/r
    tau=r*(3*r*r+q-p/(r*r))/mu
    area=r*mu
    v=mu*(r*r+q/4)
    verify(tau>0 and mu>0 and v>0, "nonextremal")
    verify(area**3<=mu**4 and area**5<=v**4, "two separate bounds")
    s=q/r**2
    product=(1+s+p/r**4)
    test=product**2-(1+s/4)**3
    verify(mu==r**3*product and v==r**5*product*(1+s/4),"normalization")
    verify((v**3<mu**5)==(test>0) and (v**3>mu**5)==(test<0),"strict sign")
    return {"r":r,"sum_a2":q,"prod_a2":p,"mu":mu,"reduced_A":area,"reduced_V":v,
            "tau":tau,"s":s,"w_cubed":q**3/mu**2,"margin":test}

def sample(data):
    total=positive=failed=passed=tied=compressions=0
    distinct, scaled, static = set(), set(), set()
    for row in data:
        n=row["D"]-3
        k=(n+2)//2
        lo,hi=map(Q,row["first"])
        u=Q(row["last"][1])
        for r,nz,b,c in itertools.product(map(Q,["1","3/4","7/2"]),range(1,k+1),
                                             map(Q,["0","1/5","1","3","9","22","65","1000"]),
                                             map(Q,["0","1/100","1/2","1","8"])):
            total+=1
            aq=[b]+[c]*(nz-1)+[Q(0)]*(k-nz)
            key = (n, r, tuple(aq))
            distinct.add(key)
            scaled.add((n, tuple(v/r**2 for v in aq)))
            # μ = r^(n−2N) ∏(r²+aᵢ²). Its radial derivative fixes the sign of T.
            mu=r**(n-2*k)*prod(r*r+v for v in aq)
            tau=n-2*k+sum(2*r*r/(r*r+v) for v in aq)
            if tau<=0:
                continue
            positive+=1
            q=sum(aq)
            area=mu*r
            V=area*r+mu*q/(n+1)
            W=q**n/mu**2
            test=mu**(n+2)-V**n
            verify(area**n<=mu**(n+1) and area**(n+2)<=V**(n+1),"PII and RII")
            x=[v/r**2 for v in aq]
            s=sum(x)
            P=prod(1+v for v in x)
            verify(W*P**2==s**n,"angular reduction")
            if test<0:
                failed+=1
                verify(W>lo**n, "violation below low cutoff")
            if test>0:
                passed+=1
                verify(0<W<u**n,"strict pass outside interval")
            if test==0:
                tied+=1
                verify(q == 0, "this grid contains only static ties")
                static.add(key)
                verify(W==0 or lo**n<=W<u**n,"equality outside interval")
            if W<lo**n:
                verify(test>=0,"small w case")
            if W>=u**n:
                verify(test<0,"large w case")
            j=max(range(k),key=lambda i:x[i])
            for t in [Q(1,10),Q(2,3),Q(1)]:
                z=[(1-t)*v for v in x]
                z[j]+=s*t
                verify(sum(z)==s and min(z)>=0,"concentration sum")
                verify(n-2*sum(v/(1+v) for v in z)>=tau,"concentration temperature")
                verify(1+s<=prod(1+v for v in z)<=P,"concentration product")
                compressions+=1
    return dict(cases=total,positive_temperature=positive,strict_passes=passed,
                equalities=tied,violations=failed,concentration_checks=compressions,
                distinct_dimensional_states=len(distinct),distinct_scaled_lists=len(scaled),
                distinct_static_ties=len(static))

def three_signs_six():
    """At fixed mass and nonzero spin norm, attain all three strict/equality cases."""
    L = Q(20)
    q = Q(1536)
    w = q / L**2
    verify(w == Q(96, 25), "spin norm")
    rows = []
    for r, p, tau, ratio in (
        (Q(3), Q(10095), Q(331, 2000), Q(393)),
        (Q(4), Q(7168), Q(71, 125), Q(400)),
        (Q(5), Q(975), Q(393, 400), Q(409)),
    ):
        # The roots of X^2 - q X + p give the squared rotation parameters.
        verify(0 < 4*p < q*q, "two distinct nonzero axes")
        verify(p == r*(L**3 - r**3 - q*r), "prescribed mass")
        full = comparisons_six(r, q, p)
        unit = comparisons_six(r/L, w, p/L**4)
        verify(full["mu"] == L**3 and unit["mu"] == 1, "mass normalization")
        verify(full["reduced_A"] == L**4*unit["reduced_A"], "area scaling")
        verify(full["reduced_V"] == L**5*unit["reduced_V"], "volume scaling")
        for name in ("s", "tau", "margin", "w_cubed"):
            verify(full[name] == unit[name], "scale invariance of "+name)
        verify(unit["tau"] == tau and unit["w_cubed"] == w**3, "temperature and norm")
        verify(unit["reduced_V"] == ratio/L**2, "reduced volume at unit mass")
        rows.append(unit)
    va, vb, vc = (r["reduced_V"] for r in rows)
    verify(va < vb == 1 < vc, "strict, equality, violation at fixed mass and norm")
    return rows

def evaluate():
    source=json.loads((ROOT/"docs/evidence/certificates.json").read_text(encoding="utf8"))
    rows=[]
    for case in source["dimensions"]:
        n=case["D"]-3
        first=endpoints(n,case["c_single"])
        last=([str(n+1)]*2 if n%2==0 else endpoints(n,case["upper_total"]))
        verify(Q(first[1])<Q(last[0]),"ordered cutoffs")
        rows.append({"D":n+3,"first":first,"last":last,"upper_exact":n%2==0})
    A=comparisons_six(1,56,0)
    B=comparisons_six("3/4",56,"2799/256")
    verify(448**2-197905==2799,"algebraic parameters")
    verify(A["mu"]==B["mu"]==57 and A["w_cubed"]==B["w_cubed"],"matching charges")
    verify(A["margin"]<0<B["margin"],"opposite signs")
    C=comparisons_six(1,64,0)
    D=comparisons_six(1,64,63)
    verify(C["s"]==D["s"] and C["margin"]<0<D["margin"],"matching s test")
    return dict(method="Rational arithmetic and outward enclosures. The odd-D upper bounds are exact.",
                dimensions=rows,equal_mass_and_norm=[A,B],equal_s=[C,D],
                three_signs_six=three_signs_six(),grid=sample(rows))

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    opts=ap.parse_args()
    res=evaluate()
    out=json.dumps(res,ensure_ascii=False,default=str,indent=2)+"\n"
    p=ROOT/"docs/evidence/conserved.json"
    if opts.write:
        p.write_text(out,encoding="utf8",newline="\n")
    else:
        verify(json.loads(out)==json.loads(p.read_text(encoding="utf8")),"stored data mismatch")
    print("PASS",res["grid"])
    print("D=6",res["dimensions"][0])
