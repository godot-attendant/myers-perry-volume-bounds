"""Rational cross-checks for the MP volume note. Python 3.10+, standard library only.

No printed decimal determines the inequalities proved by Lean. For table entries
all interval endpoints are exact rationals and the tested signs are strict.
"""
from fractions import Fraction as Q
from math import prod
from decimal import Decimal as D, localcontext
from pathlib import Path
import argparse
import random
import json

ROOT = Path(__file__).resolve().parents[1]

def check(b, detail):
    if not b:
        raise ArithmeticError(detail)

def state(n, x, r=Q(1)):
    x=[Q(t) for t in x]
    s=sum(x,Q(0))
    p=prod((1+t for t in x),start=Q(1))
    b=1+s/(n+1)
    tau=n-2*sum((t/(1+t) for t in x),Q(0))
    m=r**n*p
    v=r**(n+2)*p*b
    a=r**(n+1)*p
    margin=p*p-b**n
    check((v**n <= m**(n+2)) == (margin >= 0), "mass/volume reduction")
    check((a**(n+2) <= v**(n+1)) == (p <= b**(n+1)), "area/volume reduction")
    check(a**n <= m**(n+1) and p <= b**(n+1), "PII/RI")
    if tau>0:
        for k in [Q(101,100),Q(2),Q(9,2)]:
            check(k**n*prod(1+t/(k*k) for t in x)>p, "larger trial radius")
    return dict(total=s,product=p,boost=b,temperature_factor=tau,mass=m,volume=v,area=a,margin=margin)

def bracket(f,lo,hi,precision=14):
    """Take a sign-changing interval with a single zero and return strict rational bounds."""
    lo,hi=Q(lo),Q(hi)
    target=Q(1,10**precision)
    fl,fh=f(lo),f(hi)
    check(fl*fh<0, ("bad brackets",lo,hi,fl,fh))
    while hi-lo>target:
        mi=(lo+hi)/2
        fm=f(mi)
        if fm==0:
            lo,hi=mi-target/4,mi+target/4
            break
        if fm*fl>0:
            lo=mi
        else:
            hi=mi
    check(f(lo)*f(hi)<0, "endpoint sign")
    return lo,hi

def outward(pair,places=10):
    scale=10**places
    l,h=pair
    a=(l*scale).__floor__()
    b=(h*scale).__ceil__()
    def render(i):
        return f"{i//scale}.{i%scale:0{places}d}"
    check(Q(render(a)) <= l < h <= Q(render(b)), "outward rounding")
    return [render(a),render(b)]

def single(n,x):
    return (1+x)**2-(1+x/(n+1))**n

def edge(k,v):
    a=2*(k+v)/v
    b=2*(k+v)
    s=a+k*b-(k+1)
    check(1/a+k/b==Q(1,2), "zero-temperature relation")
    return s, (a*b**k)**2-(1+s/(2*k+2))**(2*k+1)

def table():
    rows=[]
    for d in range(6,21):
        n=d-3
        c=bracket(lambda x:single(n,x),1,64)
        cbox=outward(c)
        check(single(n,Q(cbox[0]))>0>single(n,Q(cbox[1])), "C signs")
        row={"D":d,"c_single":cbox}
        if d%2==0:
            k=(d-4)//2
            bound=Q(2)
            while edge(k,bound)[1]>0:
                bound*=2
            v=bracket(lambda t:edge(k,t)[1],1,bound,precision=16)
            vs=outward(v,14)
            vl,vh=map(Q,vs)
            sl,fl=edge(k,vl)
            sh,fh=edge(k,vh)
            check(fl>0>fh and sl<sh, "even envelope signs")
            row.update(v=vs,upper_total=outward((sl,sh),9))
        rows.append(row)
    return rows

def exp_bounds(x,degree=60):
    check(0<x<degree+2,"Taylor ratio")
    term=total=Q(1)
    for k in range(1,degree+1):
        term*=x/k
        total+=term
    rem=term*x/(degree+1)/(1-x/(degree+2))
    return total,total+rem

def limit_interval():
    lo=Q("2.51286241725233")
    hi=Q("2.51286241725234")
    check(exp_bounds(lo)[1] < (1+lo)**2, "limit lower")
    check(exp_bounds(hi)[0] > (1+hi)**2, "limit upper")
    return outward((lo,hi),14)

def examples():
    e=state(3,[64,0])
    check(e["mass"]==65 and e["volume"]==1105 and e["area"]==65,"coherent witness")
    check(e["temperature_factor"]==Q(67,65) and e["margin"]==-688, "exact value")
    check(state(3,[49,0])["margin"]>0,"lower spin control")
    check(state(3,[64,1])["margin"]>0 and state(3,[64,1])["temperature_factor"]>0,"two axes control")
    def along(t):
        return state(3,[Q(485,2)*t,t])
    ts=[Q(1,2),Q(9,10),Q(1)]
    tests=[along(t) for t in ts]
    check(all(v["temperature_factor"]>0 for v in tests), "ray temperature")
    check([v["margin"]>0 for v in tests]==[True,False,True],"re-entry signs")
    roots=[bracket(lambda t:along(t)["margin"],l,h) for l,h in zip(ts,ts[1:])]
    sroots=[outward((Q(487,2)*a,Q(487,2)*b),8) for a,b in roots]
    cubic=lambda u:u**3-244*u*u-976*u-960
    check(cubic(Q("247.95186270"))<0<cubic(Q("247.95186271")), "cubic interval")
    s=Q(248)
    check((4+2*s)**2 < (1+s/4)**3, "D=6 upper regime")
    return {"D6_witness":e,"D6_ray":tests,"D6_ray_t":[outward(pair,10) for pair in roots],
            "D6_ray_total":sroots,"D6_upper_cubic":outward(bracket(cubic,247,248),10)}

def check_sampling(rows):
    rng=random.Random(260914108)
    all_cases=phys=rev=both=0
    for row in rows:
        n=row["D"]-3
        count=(n+2)//2
        low,high=map(Q,row["c_single"])
        for j in range(96):
            x=[Q(rng.randrange(0,45),rng.choice([3,100,1000])) for _ in range(count)]
            if j%4==0: x[rng.randrange(count)]=Q(rng.randrange(1,12000),rng.choice([1,3,5,10]))
            if j%8==1: x[rng.randrange(count)]=Q(10**rng.randrange(2,11))
            q=state(n,x,Q(rng.randrange(1,7),rng.randrange(1,7)))
            all_cases+=1
            if q["temperature_factor"]<=0:
                continue
            phys+=1
            s=q["total"]
            if q["margin"]<0:
                check(max(x)>low and s>low,"large-axis condition")
                rev+=1
                i=x.index(max(x))
                qi=x[i]/(1+x[i])
                t=Q(1,150)
                check((1+2*qi*t/n)**n > 1+qi*(2*t+t*t),"entropy direction")
            else:
                if s>high: both+=1
                if "upper_total" in row:
                    check(s<Q(row["upper_total"][1]),"even cap")
    return dict(seed=260914108,total=all_cases,positive_temperature=phys,failures=rev,
                passing_above_single_cut=both)

def derivative_check():
    """Independent numerical illustration from the unnormalized Kerr–AdS equations."""
    with localcontext() as ctx:
        ctx.prec=88
        result=[]
        for n,rr,spins in [(3,1,[8,0]),(3,2,["15.5",1]),(5,3,[4,-3,0]),(6,1,[2,5,"-0.75",0])]:
            n=D(n)
            j=list(map(D,spins))
            r=D(rr)
            m=n+1
            f=prod((1+x*x for x in j),start=D(1))
            target=r**(n+2)*f*(1+sum(x*x for x in j)/m)
            def charges(t):
                y=[2*x/(1+t+((1+t)**2+4*t*x*x).sqrt()) for x in j]
                g=prod((1+z*z)/(1-t*z*z) for z in y)
                R=r*(f/g)**(1/m)
                lam=t/R**2
                a=[z*R for z in y]
                xi=[1-lam*b*b for b in a]
                mu=(1+lam*R*R)*R**n*prod(1+(b/R)**2 for b in a)/2
                red_area=R**m*prod((1+(b/R)**2)/h for b,h in zip(a,xi))
                red_M=2*mu/prod(xi)*(1+2*lam/m*sum(b*b/h for b,h in zip(a,xi)))
                red_J=[2*mu*b/(h*prod(xi)) for b,h in zip(a,xi)]
                check(abs(red_area/(r**m*f)-1)<D("1e-80"), "area drift")
                check(all(abs(v/(r**m*f)-u)<D("1e-79") for v,u in zip(red_J,j)), "J drift")
                return lam,red_M
            step=D("1e-24")
            lm,mm=charges(-step)
            lp,mp=charges(step)
            estimate=(mp-mm)/(lp-lm)
            err=abs(estimate/target-1)
            check(err<D("1e-39"),"pressure derivative")
            result.append({"D":int(n+3),"r":rr,"spins":spins,"relative_error":format(err,'.3E')})
        return result

def evaluate():
    rows=table()
    return {"method":"exact integers and rational brackets, except for numerical_derivatives",
            **examples(),"limiting_cut":limit_interval(),"dimensions":rows,
            "finite_checks":check_sampling(rows),"numerical_derivatives":derivative_check()}

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--write",action="store_true",help="replace the stored certificate after checking")
    args=parser.parse_args()
    data=evaluate()
    path=ROOT/"docs/evidence/certificates.json"
    rendered=json.dumps(data,default=str,ensure_ascii=False,indent=2)+"\n"
    if args.write:
        path.write_text(rendered,encoding="utf8",newline="\n")
    else:
        saved=json.loads(path.read_text(encoding="utf8"))
        # Decimal transcendental results can differ in their last place across platforms.
        current=json.loads(rendered)
        for obj in (current,saved):
            for row in obj["numerical_derivatives"]:
                error = D(row.pop("relative_error"))
                check(error.is_finite() and D(0) <= error < D("1e-39"),
                      "reported pressure derivative error exceeds tolerance")
        check(current==saved,"stored certificate mismatch")
    print("PASS",data["finite_checks"])
    print("D=6 zero brackets in t",data["D6_ray_t"],"and S",data["D6_ray_total"])
    print("D=6 high cutoff",data["D6_upper_cubic"])
    print("D=6 to D=20 checks, exponential Taylor bounds, and pressure differences passed.")

if __name__=="__main__":
    main()
