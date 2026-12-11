"""Run 1672 T1: PPN second order (sympy) and perihelion advance by orbit integration in the walk's local law."""
import numpy as np, sympy as sp, json
from scipy.integrate import solve_ivp
OUT={}
# ---- sympy second order
U=sp.symbols('U',positive=True)
N=(1-U/2)/(1+U/2); psi=1+U/2
gtt=sp.series(N**2,U,0,3).removeO(); grr=sp.series(psi**4,U,0,3).removeO()
beta=sp.solve(sp.Eq(gtt.coeff(U,2),2*sp.Symbol('b')),sp.Symbol('b'))[0]
gam=sp.solve(sp.Eq(grr.coeff(U,1),2*sp.Symbol('g')),sp.Symbol('g'))[0]
delta=sp.solve(sp.Eq(grr.coeff(U,2),sp.Rational(3,2)*sp.Symbol('d')),sp.Symbol('d'))[0]
OUT['sympy']=dict(gtt=str(sp.expand(gtt)),grr=str(sp.expand(grr)),beta=float(beta),gamma=float(gam),delta=float(delta),
                  perihelion_factor=float((2+2*gam-beta)/3))
# reading B (ruler fed back: psi=1/(1-s), N=1-2s, UN=2s)
s=sp.symbols('s',positive=True); psB=1/(1-s); NB=1-2*s; UN=2*s
gttB=sp.expand(sp.series(NB**2,s,0,3).removeO()); grrB=sp.expand(sp.series(psB**4,s,0,3).removeO())
bB=sp.solve(sp.Eq(gttB.coeff(s,2),2*sp.Symbol('b')*4),sp.Symbol('b'))[0]
gB=sp.solve(sp.Eq(grrB.coeff(s,1),2*sp.Symbol('g')*2),sp.Symbol('g'))[0]
OUT['sympy_B']=dict(gtt=str(gttB),grr=str(grrB),beta=float(bB),gamma=float(gB),perihelion_factor=float((2+2*gB-bB)/3))
print(OUT)

# ---- orbit integration
r,pr,Lz,m,Mp,thm=sp.symbols('r pr L m M thm',positive=True)
def make(reading,lattice=False):
    if reading=='A':
        Uu=Mp/r; Nn=(2-Uu)/(2+Uu); ps=1+Uu/2
    else:
        ss=Mp/(2*r); ps=1/(1-ss); Nn=1-2*ss     # M here is the Newtonian mass: N ~ 1 - M/r
    k2=pr**2+Lz**2/r**2
    if not lattice:
        H=Nn*sp.sqrt(m**2+k2/ps**4)
    else:
        th=m*ps**2; D=ps**2/Nn
        H=sp.acos(sp.cos(th)*sp.cos(sp.sqrt(k2)))/D
    dHdpr=sp.diff(H,pr); dHdL=sp.diff(H,Lz); dHdr=sp.diff(H,r)
    f=sp.lambdify((r,pr,Lz,m,Mp),[H,dHdpr,dHdL,dHdr],'numpy')
    return f
def advance(f,M,p,e,mm=1.0,norb=3):
    rp=p/(1+e); ra=p/(1-e)
    # solve L so that H(rp,0,L)=H(ra,0,L)
    from scipy.optimize import brentq
    g=lambda L: f(rp,0.0,L,mm,M)[0]-f(ra,0.0,L,mm,M)[0]
    L0=mm*np.sqrt(M*p)
    Lsol=brentq(g,0.5*L0,2*L0,xtol=1e-14,rtol=1e-14)
    def rhs(t,y):
        rr,ph,pp=y
        H,dp,dL,dr=f(rr,pp,Lsol,mm,M)
        return [dp,dL,-dr]
    ev=lambda t,y: y[2]; ev.direction=1; ev.terminal=False   # pr from - to +: pericentre
    y0=[ra,0.0,0.0]
    T=2*np.pi*np.sqrt(((rp+ra)/2)**3/M)*(norb+0.5)*1.02
    sol=solve_ivp(rhs,[0,T],y0,events=ev,rtol=1e-13,atol=1e-13*ra,method='DOP853',dense_output=False)
    ph=np.array([y[1] for y in sol.y_events[0]])
    # y_events positions at crossing; first event may be at t=0? start at apocentre pr=0 (direction ambiguity); drop events with ph<1
    ph=ph[ph>1.0]
    d=np.diff(ph)-2*np.pi
    return d, rp, ra
res={}
for reading in ['A','B']:
    f=make(reading)
    rows=[]
    for p in [4000.,2000.,1000.,500.]:
        e=0.3
        d,rp,ra=advance(f,1.0,p,e)
        pp=2*rp*ra/(rp+ra)
        Ein=6*np.pi*1.0/pp
        rows.append(dict(p=p,M_over_p=1/p,adv=float(d.mean()),adv_scatter=float(d.std()),ratio=float(d.mean()/Ein)))
        print(reading,rows[-1],flush=True)
    # Richardson to M/p -> 0 : ratio = a + b (M/p)
    x=np.array([1/r_['p'] for r_ in rows]); y=np.array([r_['ratio'] for r_ in rows])
    c=np.polyfit(x,y,1)
    res[reading]=dict(rows=rows,ratio_extrap=float(c[1]),slope=float(c[0]))
    print(reading,'extrapolated ratio',c[1],flush=True)
OUT['orbits']=res
json.dump(OUT,open('<local-path>','w'),indent=1)
