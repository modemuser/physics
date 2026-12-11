# Run 1742 A: the family stack on a dealt clock, exact Sturmian dealing.
import sys,io,contextlib
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import brentq
with contextlib.redirect_stdout(io.StringIO()):
    sys.path.insert(0,'<local-path>'); import lib23 as L
np.set_printoptions(precision=6,suppress=True,linewidth=170)
ii=L.ii
def Kb(kap): return L.Kmat(kap)[np.ix_(ii,ii)]
def sv(K): return np.sort(np.linalg.svd(K,compute_uv=False))
def lam(d): return np.array([1+np.sqrt(2)*np.cos(d+2*np.pi*j/3) for j in range(3)])
def sig_tri(d): return np.sort(lam(d)**2)
def Q(m): m=np.asarray(m); return m.sum()/np.sqrt(m).sum()**2
def word(q,r): return [((n+1)*q.numerator)//q.denominator-(n*q.numerator)//q.denominator for n in range(r)]
nu=2/3; d0=nu/3
print("== A0 check: sv(K(kappa=-nu)) vs lambda_j^2 (triangle): ", sv(Kb(-nu)), sig_tri(d0), "maxdiff %.1e"%np.abs(sv(Kb(-nu))-sig_tri(d0)).max())
for q in (0.8,0.5,2/9):
    print("   sv(K(-q nu)) vs sigma(q delta): maxdiff %.1e"%np.abs(sv(Kb(-q*nu))-sig_tri(q*d0)).max(), " q=%.4f"%q)
def G(K):
    Z=np.zeros((3,3)); return np.block([[Z,K],[K.conj().T,Z]])
def coin6(K,m):
    w,v=np.linalg.eigh(G(K)); return (v*np.exp(-1j*m*w))@v.conj().T
def floq_phases(Us,m=None):
    M=np.eye(6,dtype=complex)
    for U in Us: M=U@M
    return M
def invert_delta(s):  # delta such that sorted triangle spectrum has the same two ratios as s (least squares on log ratios)
    s=np.sort(s); t=np.log([s[1]/s[0],s[2]/s[1]])
    f=lambda d: np.sum((np.log([sig_tri(d)[1]/sig_tri(d)[0],sig_tri(d)[2]/sig_tri(d)[1]])-t)**2)
    from scipy.optimize import minimize_scalar
    r=minimize_scalar(f,bounds=(0.05,0.35),method='bounded',options={'xatol':1e-13}); return r.x,r.fun
K1=Kb(-nu); K0=Kb(0.0)
m=0.004   # small: m sigma_max r < pi so the phase per period is unambiguous
res={}
print("\n== A1 pure mass meeting (shift trivial, k=0): 6x6 hands(L,R) x families coin exp(-i m G(K)), G=[[0,K],[K^+,0]]; word product over one period r; phases/ (r m) = effective sigma")
print(" q      case                      eff sigma (e,mu,tau)                    ratios mu/e, tau/mu      delta_eff        Q       vs q*sigma(1)")
s1=sig_tri(d0); print(" 1      all                        %s  %.4f %.4f  %.8f  %.6f"%(s1,s1[1]/s1[0],s1[2]/s1[1],d0,Q(s1)))
for q in (Fr(8,9),Fr(3,4),Fr(2,3),Fr(1,2),Fr(1,3),Fr(2,9),Fr(1,5),Fr(1,9)):
    r=q.denominator; wd=word(q,r); qf=float(q)
    # (i)/(ii)/(iii-a): coin with K1 at events, nothing otherwise; flux per body event/holonomy: delta fixed
    C1=coin6(K1,m); I=np.eye(6)
    M=np.eye(6,dtype=complex)
    for e in wd: M=(C1 if e else I)@M
    ph=np.sort(np.abs(np.angle(np.linalg.eigvals(M))))[0::2]/r/m if False else None
    ev=np.angle(np.linalg.eigvals(M)); pos=np.sort(ev[ev>1e-12])  # positive phases (three), one per family
    eff=np.sort(pos/r/m)
    print(" %-6s (i,ii,iii-a) mass dealt, flux fixed  %s  %.4f %.4f  %.8f  %.6f  max|eff/(q s)-1|=%.1e"%(q,eff,eff[1]/eff[0],eff[2]/eff[1],invert_delta(eff)[0],Q(eff),np.abs(eff/(qf*s1)-1).max()))
    # (iii-b): flux at events (kappa=-nu), none otherwise (kappa=0): time dependent K_t
    C0=coin6(K0,m)
    M=np.eye(6,dtype=complex)
    for e in wd: M=(C1 if e else C0)@M
    ev=np.angle(np.linalg.eigvals(M)); pos=np.sort(ev[ev>1e-12]); eff=np.sort(pos/r/m)
    pred_mean=sv(qf*K1+(1-qf)*K0); lin=np.sort(qf*s1+(1-qf)*sig_tri(0.0))
    de,fun=invert_delta(eff)
    print(" %-6s (iii-b) flux dealt, mass every tick  %s  %.4f %.4f  %.8f  %.6f  [vs sv(qK+(1-q)K0) maxrel %.1e; vs q s+(1-q)s0 maxrel %.1e; fit resid %.1e]"%(q,eff,eff[1]/eff[0],eff[2]/eff[1],de,Q(eff),np.abs(eff/pred_mean-1).max(),np.abs(eff/lin-1).max(),fun))
    # (iii-c): flux counted per observer tick: kappa_eff = -q nu, coin every tick (exact K(-q nu))
    sc=sv(Kb(-qf*nu)); print(" %-6s (iii-c) flux per background tick     %s  %.4f %.4f  %.8f  %.6f  (delta_eff/delta = %.6f)"%(q,sc,sc[1]/sc[0],sc[2]/sc[1],invert_delta(sc)[0],Q(sc),invert_delta(sc)[0]/d0))
# dependence of m-linear claim on m: repeat (iii-b) q=1/2 for two m
print("\n check that A1 is first order in m only: (iii-b) q=1/2 effective sigma for m = 0.004, 0.0005:")
for mm in (0.004,0.0005):
    wd=word(Fr(1,2),2); C1=coin6(K1,mm);C0=coin6(K0,mm); M=C1@C0
    ev=np.angle(np.linalg.eigvals(M)); eff=np.sort(np.sort(ev[ev>1e-12])/2/mm); print("  m=%g"%mm,eff)

print("\n== A2 full per-tick rest phase with the family phase nu as an every-tick or per-event shift: branch j is a 2x2: S(nu)=diag(e^{-i nu},e^{i nu}), coin e^{-i mu_j sx}, mu_j = m0 sigma_j, m0=0.07")
sx=np.array([[0,1],[1,0]],complex)
def S(n): return np.diag([np.exp(-1j*n),np.exp(1j*n)])
def Cn(mu): return np.cos(mu)*np.eye(2)-1j*np.sin(mu)*sx
m0=0.07; mus=m0*s1
om1=np.arccos(np.cos(mus)*np.cos(nu)); print(" q=1: omega_j =",om1," omega_j-nu =",om1-nu)
def floq(wd,ops_event,ops_idle):
    r=len(wd); M=np.eye(2,dtype=complex)
    for e in wd: M=(ops_event if e else ops_idle)@M
    Th=np.arccos(np.clip(np.real(np.trace(M))/2,-1,1)); return Th,r
print(" q      case   omega_j(q)-nu (per tick)                     ratio to q=1 value (q^2 scaling would give q^2=%s)   mu_eff/(q mu) from cos w = cos mu_eff cos nu")
for q in (Fr(8,9),Fr(3,4),Fr(2,3),Fr(1,2),Fr(1,3),Fr(2,9),Fr(1,5)):
    r=q.denominator; wd=word(q,r); qf=float(q); out=[];mue=[];ratio=[]
    for j in range(3):
        Th,_=floq(wd,S(nu)@Cn(mus[j]),S(nu))     # (ii) mass dealt, shift every tick
        cands=[(sg*Th+2*np.pi*k)/r for sg in (1,-1) for k in range(-r,r+1)]
        w=min(cands,key=lambda c:abs(c-nu))
        out.append(w-nu); ratio.append((w-nu)/(om1[j]-nu))
        c=np.cos(w)/np.cos(nu); mue.append(np.arccos(np.clip(c,-1,1))/(qf*mus[j]))
    print(" %-6s (ii)  %s  %s  q^2=%.4f  %s"%(q,np.array(out),np.array(ratio),qf**2,np.array(mue)))
    # (i): both at events: U_event^p exactly: omega = q omega(1) (branch by nearness to q*omega1)
    out=[]
    for j in range(3):
        Th,_=floq(wd,S(nu)@Cn(mus[j]),np.eye(2))
        cands=[(sg*Th+2*np.pi*k)/r for sg in (1,-1) for k in range(-r,r+1)]
        w=min(cands,key=lambda c:abs(c-qf*om1[j])); out.append(w/(qf*om1[j]))
    print(" %-6s (i)   omega_j(q)/(q omega_j(1)) = %s"%(q,np.array(out)))
