"""Regenerate vector figures directly from the two horizon equations.
The proof does not use plots. The script is offline and deterministic with
the Python, Matplotlib and NumPy versions recorded in paper/README.md.
"""
from pathlib import Path
import os
import json
import math
import datetime
ROOT=Path(__file__).resolve().parents[1]
os.environ.setdefault("MPLCONFIGDIR",str(ROOT/".work/matplotlib"))
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator
import numpy as np

INK="#132f45"
MUTED="#445d6a"
TEAL="#006b59"
RUST="#a23c1e"
GOOD="#d1efe5"
BAD="#f9dfd2"
GRID="#c7d5d8"
mpl.rcParams.update({
    "font.family":"DejaVu Sans","font.size":8.7,"text.color":INK,
    "axes.spines.top":False,"axes.spines.right":False,
    "axes.edgecolor":MUTED,"axes.labelcolor":INK,"axes.linewidth":.6,
    "xtick.color":MUTED,"ytick.color":MUTED,
    "xtick.major.width":.6,"ytick.major.width":.6,
    "xtick.major.size":2.4,"ytick.major.size":2.4,
    "xtick.labelsize":7.35,"ytick.labelsize":7.35,
    "axes.labelsize":8.6,"mathtext.fontset":"stix",
    "pdf.fonttype":42,"svg.fonttype":"path","svg.hashsalt":"MP-volume-1",
    "lines.solid_capstyle":"round","figure.facecolor":"white","axes.facecolor":"white",
})
data=json.loads((ROOT/"docs/evidence/certificates.json").read_text(encoding="utf8"))
def mid(interval):
    return sum(map(float,interval))/2
C=26+6*math.sqrt(21)
U=mid(data["D6_upper_cubic"])
def band(s):
    return 4*s/(4+s)
lo,hi=band(C),band(U)
def write(fig,name,alt):
    out=ROOT/"paper/figures"
    out.mkdir(parents=True,exist_ok=True)
    date=datetime.datetime(2026,12,12,tzinfo=datetime.timezone.utc)
    fig.savefig(out/(name+".pdf"),metadata={"CreationDate":date,"Creator":"MP volume note","Subject":alt})
    if name=="regions":
        svg=ROOT/"docs/regions.svg"
        fig.savefig(svg,metadata={"Date":date.isoformat(),"Title":alt,"Creator":"MP volume note"})
        raw=svg.read_text(encoding="utf8")
        raw=raw.replace("<svg ",'<svg role="img" aria-label="'+alt+'" ',1)
        clean = "\n".join(line.rstrip() for line in raw.splitlines()) + "\n"
        svg.write_text(clean,encoding="utf8",newline="\n")
    plt.close(fig)

def pos_root(a,b):
    """Solve a z^3 + b z = 1 with z positive and b a vector."""
    lo0=np.zeros_like(b)
    hi0=np.ones_like(b)
    for _ in range(64):
        z=(lo0+hi0)*.5
        under=a*z**3+b*z<1
        lo0=np.where(under,z,lo0)
        hi0=np.where(under,hi0,z)
    z=(hi0+lo0)*.5
    if np.max(np.abs(a*z**3+b*z-1))>2e-14:
        raise ArithmeticError("cubic residual")
    return z

def dot(ax,x,y,text,dx,dy,color):
    ax.plot(x,y,marker="o",ms=4.85,mfc=color,mec="white",mew=.7,zorder=6,clip_on=False)
    ax.annotate(text,(x,y),xytext=(dx,dy),textcoords="offset points",
                color=color,fontsize=8.25,fontweight="bold",ha="center",va="center",zorder=5)

def regions():
    fig,axs=plt.subplots(1,2,figsize=(7.17,3.06))
    fig.subplots_adjust(left=.083,right=.98,top=.826,bottom=.199,wspace=.32)
    ax=axs[0]
    ax.set_title("(a)   Horizon-scaled spins",loc="left",fontsize=9.8,color=INK,pad=12,weight="semibold")
    s=np.unique(np.r_[np.linspace(0,285,1800),6.,C,U])
    cap=np.minimum(1,s*s/(4*(s+3)))
    boundary=((1+s/4)**1.5-(1+s))/(s+3)
    split=np.clip(boundary,0,cap)
    ax.fill_between(s,0,split,color=BAD,lw=0)
    ax.fill_between(s,split,cap,color=GOOD,lw=0)
    idx=(s>=C)&(s<=U)
    ax.plot(s[idx],boundary[idx],color=INK,lw=1.3)
    ax.plot(s[s<=6],cap[s<=6],color=MUTED,lw=.7)
    ax.plot([6,285],[1,1],color=MUTED,dashes=(3,2),lw=.9)
    ax.plot(C,0,"o",color=INK,ms=3.1,zorder=7,clip_on=False)
    ax.plot(U,1,"o",mfc="white",mec=INK,ms=4,zorder=7)
    ax.text(C-6,.052,r"$c$",ha="right",fontsize=11)
    ax.text(U+.7,.908,r"$U$",ha="left",fontsize=10)
    dot(ax,64,0,"A",9,7,RUST)
    dot(ax,64,63/67,"B",10,0,TEAL)
    ax.text(60,.595,r"$L_M>L_V$",color=TEAL,ha="center",fontsize=10.7)
    ax.text(213,.265,r"$L_M<L_V$",color=RUST,ha="center",fontsize=10.7)
    ax.set(xlim=(0,285),ylim=(0,1.04),xlabel=r"$s=x_1+x_2$",ylabel=r"$x_1x_2/(s+3)$")
    ax.set_xticks([0,50,100,150,200,250])
    ax.set_yticks([0,.25,.5,.75,1],["0",".25",".50",".75","1"])
    ax=axs[1]
    ax.set_title("(b)   Fixed mass, varying spin norm",loc="left",fontsize=9.8,color=INK,pad=12,weight="semibold")
    w=np.unique(np.r_[np.linspace(3.55,4.055,2000),lo,hi])
    top=pos_root(1,w)
    bot=pos_root(4,2*w)
    cut=np.sqrt(np.maximum(1-w/4,0))
    if not np.all(top>bot):raise ArithmeticError("empty physical slice")
    for a,z in ((lo,top),(hi,bot)):
        j=np.where(w==a)[0][0]
        if abs(cut[j]-z[j])>1e-10:raise ArithmeticError("wrong endpoint")
    part=np.clip(cut,bot,top)
    ax.fill_between(w,bot,part,color=GOOD,lw=0)
    ax.fill_between(w,part,top,color=BAD,lw=0)
    ax.plot(w,top,color=MUTED,lw=.9)
    ax.plot(w,bot,color=MUTED,lw=.9,dashes=(3,2))
    mask=(w>=lo)&(w<=hi)
    ax.plot(w[mask],cut[mask],color=INK,lw=1.3)
    def z(t):return math.sqrt(1-t/4)
    ax.plot(lo,z(lo),"o",color=INK,ms=3.2,zorder=6)
    ax.plot(hi,z(hi),"o",mfc="white",mec=INK,ms=4,zorder=6)
    ax.text(lo,.273,r"$\ell$",ha="center",fontsize=10.5)
    ax.text(hi,.108,r"$u$",ha="center",fontsize=10.5)
    wc=56/57**(2/3)
    zc=57**(-1/3)
    zd=.75*zc
    if not zd<z(wc)<zc:raise ArithmeticError("opposite signs")
    ax.plot([wc,wc],[zd,zc],lw=.85,dashes=(1.4,1.8),c=MUTED)
    dot(ax,wc,zc,"C",9,-5.5,RUST)
    dot(ax,wc,zd,"D",-9,0,TEAL)
    ax.text(3.652,.185,r"$L_M>L_V$",color=TEAL,ha="center",fontsize=10.7)
    ax.text(3.979,.198,r"$L_M<L_V$",color=RUST,ha="center",fontsize=10.7)
    ax.set(xlim=(3.55,4.055),ylim=(.103,.287),xlabel=r"$w=(a_1^2+a_2^2)/\mu^{2/3}$",ylabel=r"$z=r_+/\mu^{1/3}$")
    ax.set_xticks([3.6,3.7,3.8,3.9,4.0])
    ax.set_yticks([.12,.16,.20,.24,.28],[".12",".16",".20",".24",".28"])
    write(fig,"regions","Six-dimensional mass and volume ordering at fixed horizon-scaled spin and at fixed mass. The dotted segment links states C and D at one spin norm.")

def ray():
    fig,ax=plt.subplots(figsize=(6.8,2.46))
    fig.subplots_adjust(left=.092,right=.978,top=.94,bottom=.224)
    roots=list(map(mid,data["D6_ray_t"]))
    def margin(t):return ((1+242.5*t)*(1+t))**2-(1+243.5*t/4)**3
    for x in roots:
        if abs(margin(x))>1e-5:raise ArithmeticError("root residual")
    ax.axvspan(*roots,fc=BAD,lw=0,zorder=0)
    ax.axhline(0,color=MUTED,lw=.7,zorder=1)
    for i,(a,b) in enumerate(zip([.82,*roots],[*roots,1.])):
        t=np.linspace(a,b,200)
        ax.plot(t,margin(t),lw=1.65,c=RUST if i==1 else TEAL)
    for x,side in zip(roots,["left","right"]):
        ax.plot(x,0,"o",ms=3.4,c=INK)
        ax.annotate(f"{x:.6f}",(x,0),xytext=(6 if side=="left" else -6,9),
                    textcoords="offset points",fontsize=8.4,ha=side)
    ax.text(.917,155,r"$L_M<L_V$",fontsize=11,color=RUST,ha="center")
    ax.text(.852,210,r"$L_M>L_V$",fontsize=10.5,color=TEAL,ha="center")
    ax.text(.972,210,r"$L_M>L_V$",fontsize=10.5,color=TEAL,ha="center")
    ax.set(xlabel=r"$t$",ylabel=r"$P^2-B^3$",xlim=(.82,1.),ylim=(-136,307))
    ax.set_xticks([.82,.85,.88,.91,.94,.97,1])
    ax.set_yticks([-100,0,100,200,300])
    write(fig,"ray","Two positive roots on a ray of fixed spin ratio, both at positive temperature.")

if __name__=="__main__":
    regions()
    ray()
    print("Generated regions.pdf, ray.pdf and the README vector graphic.")
