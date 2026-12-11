"""Run 1672 T2: do the field's own walkers obey the two rules? Radial net, fixed-point iteration densities -> (N, psi) -> dynamics -> densities.
Reading A: intermediate places of a stretched link are q = 2 places with the same scatter S=(2/q)J-1 = pure transmission: routing untouched, holds only.
Reading C: every place on a stretched link scatters like a node (conduction 1/L)."""
import numpy as np, json, sympy as sp
from scipy.linalg import solve_banded
OUT={}
r0=4.0; J=400; R=r0+J
r=r0+np.arange(J+1)
cw=(r[:-1]+0.5)**2           # shell area weights of links j,j+1
T=1.0
def solve_profile(Lmid, nin, nout):
    """stationary harmonic-with-conductance: sum over links c/L (n_j - n_{j+1}) flux conservation, Dirichlet ends"""
    c=cw/Lmid
    n=np.zeros(J+1); n[0]=nin; n[-1]=nout
    # interior j=1..J-1: c[j-1](n_j-n_{j-1}) - c[j](n_{j+1}-n_j)=0
    ab=np.zeros((3,J-1)); rhs=np.zeros(J-1)
    for j in range(1,J):
        ab[1,j-1]=c[j-1]+c[j]
        if j>1: ab[2,j-2]=-c[j-1]
        if j<J-1: ab[0,j]=-c[j]
    rhs[0]+=c[0]*nin; rhs[-1]+=c[J-1]*nout
    n[1:-1]=solve_banded((1,1),ab,rhs)
    return n
def run(U0, reading, iters=40):
    nin=T/2*(1+U0/2); nout=T/2           # n_omega
    Lm=np.ones(J)                        # first guess: flat
    hist=[]
    nprev=None
    for it in range(iters):
        n=solve_profile(Lm,nin,nout)
        psi=2*n/T; psim=0.5*(psi[:-1]+psi[1:])
        if reading=='A':
            Lm_new=np.ones(J)            # routing untouched: node-to-node conduction does not see L
        else:
            Lm_new=psim**2               # conduction 1/L, L=psi^2
        d=np.abs(n-nprev).max() if nprev is not None else np.nan
        hist.append(float(d)); nprev=n
        Lm=Lm_new
    return n,hist
rows={}
for U0 in [0.2,0.5,1.0,1.9]:
    rowA={}
    for reading in ['A','C']:
        n,hist=run(U0,reading)
        # profile checks
        psi=2*n/T; Ucount=2*(psi-1)           # U from psi = 1+U/2
        nin=T/2*(1+U0/2)
        # reading A: omega harmonic: n_omega -T/2 = (nin-T/2) * (1/r-1/R)/(1/r0-1/R)
        harmA=T/2+(nin-T/2)*(1/r-1/R)/(1/r0-1/R)
        # reading C: 1/n harmonic
        invn=1/nin+(1/(T/2)-1/nin)*(1/r0-1/r)/(1/r0-1/R)
        harmC=1/invn
        rowA[reading]=dict(iter_changes=hist[:8],last_change=hist[-1],
                           maxdev_from_harmonic_n=float(np.abs(n-harmA).max()),
                           maxdev_from_harmonic_1_over_n=float(np.abs(n-harmC).max()))
    rows[str(U0)]=rowA
    print(U0,json.dumps(rowA,indent=None),flush=True)
OUT['profiles']=rows
# second-order coefficients of the fixed points (sympy): reading A: N=(2-U)/(2+U), psi=1+U/2 (U = M/r harmonic); reading C: psi=1/(1-s), N=1-2s
U=sp.symbols('U'); 
OUT['expansions']=dict(
 A=dict(clock_N=str(sp.series((2-U)/(2+U),U,0,3).removeO()),ruler_psi2=str(sp.series((1+U/2)**2,U,0,3).removeO()),ruler_psi4=str(sp.series((1+U/2)**4,U,0,3).removeO()),speed_N_over_psi2=str(sp.series((2-U)/(2+U)/(1+U/2)**2,U,0,3).removeO())),
 C=dict(clock_N=str(sp.series(1-U,U,0,3).removeO()),ruler_psi2=str(sp.series((1/(1-U/2))**2,U,0,3).removeO()),ruler_psi4=str(sp.series((1/(1-U/2))**4,U,0,3).removeO()),speed_N_over_psi2=str(sp.series((1-U)*(1-U/2)**2,U,0,3).removeO()),note='U = U_N, the Newtonian potential (N = 1 - U_N exactly)'))
# occupation per place vs flux: the hold 1/N per visit
Ugrid=np.array([0.0,0.2,0.5,1.0,1.5,1.9]); Nn=(2-Ugrid)/(2+Ugrid); psi=1+Ugrid/2
OUT['occupation']=dict(U=Ugrid.tolist(),N=Nn.tolist(),T_place_occupation_over_T=(1/Nn).tolist(),
  shares_unchanged=True,
  absolute_occupation_ruler_L=((psi/Nn)**2).tolist(),L_shares=(psi**2).tolist(),
  speed_shares_N_over_L=(Nn/psi**2).tolist(), speed_absolute_occ=(Nn/(psi/Nn)**2).tolist())
# first-order K for the absolute-occupation reading
s_=sp.symbols('U'); sp_abs=(2-s_)/(2+s_)**1/((1+s_/2)/((2-s_)/(2+s_)))**2
OUT['occupation']['K_absolute_occ_reading']=float(-sp.diff(sp.series(sp_abs,s_,0,2).removeO(),s_).subs(s_,0))
# fine chain check: arrival rates at nodes with L_j intermediate transmitting places per link equal the lumped chain
rng=np.random.default_rng(1)
Jf=60
rr=np.arange(Jf+1)+4.0; cwf=(rr[:-1]+0.5)**2
# lumped embedded chain: hop up with prob c_j/(c_{j-1}+c_j)
def stationary(P,src):   # arrival rates lam = lam P + src
    n=P.shape[0]; return np.linalg.solve(np.eye(n)-P.T,src)
Pn=np.zeros((Jf+1,Jf+1)); 
for j in range(1,Jf):
    a,b=cwf[j-1],cwf[j]
    Pn[j,j-1]=a/(a+b); Pn[j,j+1]=b/(a+b)
src=np.zeros(Jf+1); src[Jf]=1.0   # unit injection at the reservoir node (it injects, nodes 0 and Jf absorb/emit)
lam_lump=stationary(Pn,src)
Ls=rng.integers(1,9,size=Jf)         # places per link, arbitrary
# fine chain: states = nodes + intermediate places; moving outward link j->j+1 passes Ls[j]-1 places in sequence, then arrives at node j+1
# intermediate places are visited in order; a walker enters link j from node j in direction chosen at node j
idx={}; cnt=0
for j in range(Jf+1): idx[('n',j)]=cnt; cnt+=1
for j in range(Jf):
    for d in (+1,-1):
        for s_ in range(Ls[j]-1): idx[('p',j,d,s_)]=cnt; cnt+=1
Pf=np.zeros((cnt,cnt))
for j in range(1,Jf):
    for d,pp in ((+1,Pn[j,j+1]),(-1,Pn[j,j-1])):
        link=j if d==+1 else j-1
        first=('p',link,d,0) if Ls[link]-1>0 else ('n',j+d)
        Pf[idx[('n',j)],idx[first]]+=pp
for j in range(Jf):
    for d in (+1,-1):
        for s_ in range(Ls[j]-1):
            here=idx[('p',j,d,s_)]
            nxt=('p',j,d,s_+1) if s_+1<Ls[j]-1 else ('n',j+1 if d==+1 else j)
            Pf[here,idx[nxt]]=1.0
srcf=np.zeros(cnt); srcf[idx[('n',Jf)]]=1.0
lamf=stationary(Pf,srcf)
OUT['fine_chain']=dict(max_diff_node_arrival_rates=float(max(abs(lamf[idx[('n',j)]]-lam_lump[j]) for j in range(Jf+1))),
    note='node arrival rates with 1..8 transmitting places per link equal the lumped chain; occupation of a link = arrival x places x hold')
print(OUT['fine_chain'],OUT['occupation']['K_absolute_occ_reading'])
json.dump(OUT,open('<local-path>','w'),indent=1)
