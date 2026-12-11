import numpy as np, sympy as sp, itertools
from math import *
w=2*pi/3
# ---------- A ----------
psi,th=sp.symbols('psi theta',positive=True)
sz=sp.Matrix([[1,0],[0,-1]]); sx=sp.Matrix([[0,1],[1,0]])
H=sp.cos(th)*sz+sp.sin(th)*sx
print("H^2 =",sp.simplify(H*H))
e0=sp.Matrix([1,0]); print("H e0 =",list(H*e0))
# reflection axis angle theta/2: H = R(theta/2)-reflection: check H (cos(th/2),sin(th/2)) = same
v=sp.Matrix([sp.cos(th/2),sp.sin(th/2)]); print("H fixes (cos th/2, sin th/2):",sp.simplify(H*v-v))
ids={"p=omega (theta=psi)":sp.sin(psi)**2,"p=alpha":sp.cos(psi)**2,"p=4 a w":4*sp.sin(psi)**2*sp.cos(psi)**2,
     "p=2 sqrt(a w)":2*sp.sin(psi)*sp.cos(psi),"p=2 a w":2*sp.sin(psi)**2*sp.cos(psi)**2}
for k,e in ids.items(): print(k,"at psi=45deg:",sp.nsimplify(e.subs(psi,sp.pi/4)))
# ---------- B ----------
def sig(A,d): return np.array([1+A*cos(d+w*j) for j in range(3)])
def masses(A,d): return sig(A,d)**2
def fitAd(m,order):
    r=np.sqrt(np.array([m[o] for o in order])); s=r.sum()/3; sg=r/s
    c=sum(sg[j]*np.exp(-1j*w*j) for j in range(3))*2/3
    return abs(c),np.angle(c)
lept=[0.51099895,105.6583755,1776.86]
conv=None
for o in itertools.permutations(range(3)):
    A,d=fitAd(lept,o)
    if abs(d-2/9)<5e-3: conv=o
print("lepton conv",conv,fitAd(lept,conv))
d0=2/9
def lm(U,rule,d=d0):
    om=(1+U/2)/2; al=1-om
    p={"omega":om,"alpha":al,"2aw":2*al*om}[rule]
    A=2*sqrt(p); return masses(A,d), p
# order of lepton: j=conv index meaning: conv gives order list: j-th slot holds particle conv[j]
def part(m): # return dict e,mu,tau by conv
    out={}
    for j,o in enumerate(conv): out[o]=m[j]
    return out[0],out[1],out[2]
for rule in ("omega","alpha","2aw"):
    h=1e-6
    mp,_=lm(h,rule); mm,_=lm(-h,rule); m0,p0=lm(0,rule)
    e1,u1,t1=part(mp); e2,u2,t2=part(mm); e0,u0,t0=part(m0)
    k_mue=(log(u1/e1)-log(u2/e2))/(2*h); k_taumu=(log(t1/u1)-log(t2/u2))/(2*h); k_e=(log(e1)-log(e2))/(2*h)
    k_mu=(log(u1)-log(u2))/(2*h); k_tau=(log(t1)-log(t2))/(2*h)
    # second derivative for 2aw
    k2=(log(u1/e1)+log(u2/e2)-2*log(u0/e0))/h**2
    print(f"rule {rule}: p0={p0}, masses(M0=1) e,mu,tau={e0:.5f},{u0:.4f},{t0:.4f} ratios mu/e={u0/e0:.2f} tau/mu={t0/u0:.3f}")
    print(f"   dln(mu/e)/dU={k_mue:.4f}  dln(tau/mu)/dU={k_taumu:.4f}  dln m_e/dU={k_e:.4f} dln m_mu/dU={k_mu:.4f} dln m_tau/dU={k_tau:.4f}  d2 ln(mu/e)/dU2={k2:.3f}")
    for nm,U in (("Sun at Earth",9.9e-9),("Earth surface",6.96e-10),("annual p-p",3.3e-10),("NS U=0.2",0.2),("NS U=0.4",0.4)):
        mU,pU=lm(U,rule); eU,uU,tU=part(mU)
        print(f"   {nm:14s} U={U:.3g}: Q={mU.sum()/np.abs(sig(2*sqrt(pU),d0)).sum()**2:.6f} d(mu/e)/(mu/e)={(uU/eU)/(u0/e0)-1:+.3e} d(tau/mu)={(tU/uU)/(t0/u0)-1:+.3e} d m_e={eU/e0-1:+.3e}")
    if rule=="omega":
        ke=k_e
        for nm,eta in (("MICROSCOPE |eta|<~4e-15",4e-15),):
            df=(22/47.867-78/195.084)*5.486e-4
            print(f"   EP: composition difference Delta f_e(Ti-Pt)={df:.3e}; |k_e| < {eta/df:.2e} vs k_e={ke:.2f}: factor {abs(ke)/(eta/df):.2e} over")
        # e/p clock bound: k ~ 1e-5 (from memory)
        print("   mass-ratio clock bound (e/p, from memory ~1e-5 per unit potential): factor",abs(ke)/1e-5,"over")
# Koide Q exactly
Us=sp.symbols('U'); om=(1+Us/2)/2; al=1-om
print("Q(p=omega)=",sp.simplify((1+2*om)/3)," Q(p=2aw)=",sp.simplify((1+4*al*om)/3), sp.series(sp.simplify((1+4*al*om)/3),Us,0,3))
# ---------- C ----------
def Qm(m): m=np.array(m,float); return m.sum()/np.sqrt(m).sum()**2
sets={"conv":dict(up=[2.16,1273,172570],down=[4.70,93.5,4183]),"MZ":dict(up=[1.27,619,171700],down=[2.90,55.0,2890])}
# rough one-loop running, alpha_s from memory
def run_factor(a1,a2,nf): return (a2/a1)**(12/(33-2*nf))
als={2.0:0.30,4.18:0.225,91.19:0.118,172.6:0.108,1.27:0.38}
# light quarks u,d,s at 2 GeV -> others to 2 GeV: c(mc)->2 GeV nf=4, b(mb)->2 GeV nf=4, t(mt)->mb nf=5, then ->2 GeV nf=4
cto2=run_factor(als[1.27],als[2.0],4); bto2=run_factor(als[4.18],als[2.0],4); tto2=run_factor(als[172.6],als[4.18],5)*run_factor(als[4.18],als[2.0],4)
up2=[2.16,1273*cto2,172570*tto2]; dn2=[4.70,93.5,4183*bto2]
print("rough 2 GeV: c/b/t factors",cto2,bto2,tto2,"up",up2,"down",dn2)
sets["2GeV rough"]=dict(up=up2,down=dn2)
win={}
for nm,s in sets.items():
    for t in ("up","down"):
        Q=Qm(s[t]); A,d=fitAd(s[t],conv)
        win[(nm,t)]=(Q,(3*Q-1)/2,A*A,d); print(nm,t,f"Q={Q:.4f} p=(3Q-1)/2={(3*Q-1)/2:.4f} A^2={A*A:.3f} (4p) delta={d:.4f}")
from fractions import Fraction as F
rungs={"E9":(F(8,15),F(5,6)),"E13":(F(11,21),F(5,21)),"E18":(F(1,6),F(35,156)),"E25":(F(83,219),F(56,219)),"E38":(F(1229,5133),F(905,5133))}
cands=[]
for r,(sc,sh) in rungs.items():
    g=F(2,3)*(sc-sh)
    L={"s_c":sc,"s_h":sh,"1-s_c":1-sc,"1-s_h":1-sh,"1/2+g/2":F(1,2)+g/2,"1/2-g/2":F(1,2)-g/2,"1/2+(sc-sh)/2":F(1,2)+(sc-sh)/2,"1/2-(sc-sh)/2":F(1,2)-(sc-sh)/2,"s_c+s_h":sc+sh,"|s_c-s_h|":abs(sc-sh),"s_c s_h":sc*sh}
    for k,v in L.items():
        if 0<v<=1: cands.append((f"{r}:{k}",v))
for v in (F(1,3),F(2,3),F(1,4),F(3,4)): cands.append(("fixed",v))
print("number of candidates:",len(cands))
for t,lo,hi in (("down",0.597,0.618),("up",0.747,0.833)):
    print(t,"window",lo,hi)
    for nm,v in cands:
        if lo<=float(v)<=hi: print("   hit",nm,v,float(v))
print("expected chance hits uniform: down",len(cands)*(0.618-0.597),"up",len(cands)*(0.833-0.747))
# two-ratio tests
def ratios(m): m=sorted(m); return m[1]/m[0],m[2]/m[1]
def test(p,d): return ratios(masses(2*sqrt(p),d))
for nm in ("conv","MZ","2GeV rough"):
    print("data",nm,"up ratios",ratios(sets[nm]["up"]),"down",ratios(sets[nm]["down"]))
print("--- fixed (p,delta) tests")
for t,plist,dlist in (("down",[3/5,0.6180,0.5970],[1/9,2/27,2/9,1/9*0+0.110]),("up",[5/6,3/4,7/9],[2/27,1/9,2/9])):
    for p in plist:
        for d in dlist:
            print(t,f"p={p:.4f} delta={d:.4f} Q={(1+2*p)/3:.4f} ratios=",tuple(round(x,1) for x in test(p,d)))
# up: p=5/6, delta free to hit t/c at each scale, predict c/u
from scipy.optimize import brentq
for nm in ("conv","MZ","2GeV rough"):
    for t,p in (("up",5/6),("up",3/4),("down",3/5)):
        rd=ratios(sets[nm][t])
        best=[]
        for d in np.linspace(0,0.6,60001):
            r=test(p,d)
            best.append((abs(log(r[1]/rd[1])),d,r))
        b=min(best); print(nm,t,f"p={p:.3f}: delta fitting heavy ratio {b[1]:.4f}, ratios {tuple(round(x,1) for x in b[2])} vs data {tuple(round(x,1) for x in rd)}")
# ---------- D ----------
dl,dd,du=2/9,1/9,2/27
print("delta ratios",dd/dl,du/dl)
forms={}
for nm,(a,b) in {"lep p=1/2":(1/2,1/2),"down p=3/5":(2/5,3/5),"up p=5/6":(1/6,5/6),"1/3,2/3":(1/3,2/3)}.items():
    print(nm,"a*b=",a*b,"a*b/ (2/9)",a*b/(2/9),"b(1-b)*k")
for n,N in (("deltas",[dl,dd,du]),):
    print("delta*27/2:",[x*27/2 for x in N],"delta*9:",[x*9 for x in N])
