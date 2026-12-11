"""Run 1672 T3: a real non-uniform 2D net (square net of nodes, Grover scatter S = J/2 - 1, 4 links, c = 1/sqrt2 per event) with
rule 1 (places per node link L = SC psi^2, integer, ordered or random dither) and rule 2 (hold 1/N ticks per place: link delay D = L/N, integer).
Intermediate places transmit (q = 2: S = (2/q)J - 1 is the swap), so a link is a delay line. Unitary delay-line walk; wave packet sent past an IMPOSED profile.
Compare with eikonal ray ensemble of the SAME lattice law H = omega(k)/D(x), omega = arccos((cos kx + cos ky)/2), Wigner-sampled.
usage: python t3.py profile(b|log) b SC dither(kron|rand) [M]"""
import numpy as np, json, sys, time
from scipy.integrate import solve_ivp
prof=sys.argv[1]; b=float(sys.argv[2]); SC=int(sys.argv[3]); dith=sys.argv[4]
Mmass=float(sys.argv[5]) if len(sys.argv)>5 else 1.0
G=300; cx=100.5; cy=150.5; EPS=4.0; RLOG=100.0
import os
k0=float(os.environ.get('K0','0.5')); sx=float(os.environ.get('SX','14')); sy=float(os.environ.get('SY','16')); TAG=os.environ.get('TAG',''); x0=25.0; y0=cy+b
tA,tB=275*SC,362*SC      # measurement times
def Ufun(x,y):
    r=np.sqrt((x-cx)**2+(y-cy)**2+EPS**2)
    if prof=='1/r': return Mmass/r
    if prof=='log': return np.where(r<RLOG, Mmass*np.log(RLOG/r), 0.0)   # Mmass = mu
def Nps(U):
    return (2-U)/(2+U), 1+U/2
def Dreal(x,y):
    N,ps=Nps(Ufun(x,y)); return SC*ps**2/N
def Lreal(x,y):
    N,ps=Nps(Ufun(x,y)); return SC*ps**2
# ---- integer delay maps: link leaving (i,j) in direction d: midpoint
g1=0.6180339887498949; g2=0.7548776662466927
ii,jj=np.meshgrid(np.arange(G),np.arange(G),indexing='ij')
dirs=[(1,0),(-1,0),(0,1),(0,-1)]
rng=np.random.default_rng(7)
def phi(off,i,j):
    if dith=='kron': return (off+ i*g1 + j*g2)%1.0
    return rng.random(i.shape)
Dsrc=[]; Lsrc=[]
for n,(dx,dy) in enumerate(dirs):
    mx=ii+0.5*dx; my=jj+0.5*dy
    N,ps=Nps(Ufun(mx,my))
    # one integer per undirected link: key by the lower endpoint
    lo_i=np.minimum(ii,ii+dx); lo_j=np.minimum(jj,jj+dy)
    horiz=1 if dx!=0 else 0
    f1=phi(0.31+0.2*horiz,lo_i,lo_j); f2=phi(0.67+0.1*horiz,lo_i,lo_j)
    if dith=='rand':   # same random number for both directions of a link: regenerate keyed by lower endpoint
        rr=np.random.default_rng(1000+horiz); R1=rr.random((G+1,G+1)); R2=rr.random((G+1,G+1))
        f1=R1[lo_i,lo_j]; f2=R2[lo_i,lo_j]
    L=np.floor(SC*ps**2+f1)
    D=np.floor(L/N+f2).astype(int)
    D=np.maximum(D,1)
    Dsrc.append(D); Lsrc.append(L)
Dmax=max(int(d.max()) for d in Dsrc); P=Dmax+2
print('Dmax',Dmax,'mean D far',Dsrc[0][5,5],flush=True)
# ---- Bloch eigenvector at k=(k0,0)
ev_=np.array([[1,0],[-1,0],[0,1],[0,-1]],float)
S=np.eye(4)-0.5*np.ones((4,4))   # = -(J/2-1): puts the mobile band at quasi-energy 0 (the Grover sign leaves it at pi)
def Mk(kx,ky): return np.diag(np.exp(-1j*(ev_@np.array([kx,ky]))))@S
w,V=np.linalg.eig(Mk(k0,0.0))
om_expected=np.arccos((np.cos(k0)+1)/2)
sel=np.argmin(np.abs(w-np.exp(-1j*om_expected)))
v=V[:,sel]; v/=np.linalg.norm(v)
# ---- state
buf=[np.zeros((P,G,G),complex) for _ in range(4)]
env=np.exp(-((ii-x0)**2)/(4*sx**2)-((jj-y0)**2)/(4*sy**2))
phase=np.exp(1j*(k0*ii))
Dbar=Dreal(x0,y0); eps=om_expected/Dbar
for n,(dx,dy) in enumerate(dirs):
    # incoming link delay to node (i,j) moving direction n: source (i-dx,j-dy)
    Din=np.zeros((G,G),int)
    sl_src=(slice(max(0,-dx),G-max(0,dx)),slice(max(0,-dy),G-max(0,dy)))
    sl_dst=(slice(max(0,dx),G-max(0,-dx)),slice(max(0,dy),G-max(0,-dy)))
    Din[sl_dst]=Dsrc[n][sl_src]
    for s in range(0,Dmax+1):
        m=Din>s
        buf[n][s%P][m]=(env*phase*v[n]*np.exp(-1j*eps*s)/np.sqrt(Dbar))[m]
# scatter index arrays
idx=[]
for n,(dx,dy) in enumerate(dirs):
    sl_src=(slice(max(0,-dx),G-max(0,dx)),slice(max(0,-dy),G-max(0,dy)))
    sl_dst=(slice(max(0,dx),G-max(0,-dx)),slice(max(0,dy),G-max(0,-dy)))
    Xs,Ys=np.meshgrid(np.arange(sl_src[0].start,sl_src[0].stop),np.arange(sl_src[1].start,sl_src[1].stop),indexing='ij')
    Xd,Yd=Xs+dx,Ys+dy
    idx.append((Xs,Ys,Xd,Yd,Dsrc[n][Xs,Ys]))
def prob(): 
    return sum((np.abs(buf[n])**2).sum(0) for n in range(4))
def cent():
    p=prob(); tot=p.sum()
    return (p*ii).sum()/tot,(p*jj).sum()/tot,tot
t0=time.time(); rec={}
norm0=prob().sum(); xs0=cent()
for t in range(tB+1):
    a=[buf[n][t%P].copy() for n in range(4)]
    for n in range(4): buf[n][t%P]=0
    sa=0.5*(a[0]+a[1]+a[2]+a[3])
    for n in range(4):
        out=a[n]-sa
        Xs,Ys,Xd,Yd,Dd=idx[n]
        sl=out[Xs,Ys]
        buf[n][(t+Dd)%P,Xd,Yd]+=sl
    if t in (tA,tB):
        c=cent(); rec[t]=c
        p=prob(); rec[('refl',t)]=float(p[:100,:].sum()/p.sum()); rec[('norm',t)]=float(p.sum()/norm0)
        print(t,c,rec[('refl',t)],rec[('norm',t)],time.time()-t0,flush=True)
slope_walk=(rec[tB][1]-rec[tA][1])/(rec[tB][0]-rec[tA][0])
# ---- ray ensemble (same lattice law, real-valued D)
def Hfun_grad(x,y,kx,ky):
    eh=1e-5
    c=(np.cos(kx)+np.cos(ky))/2; om=np.arccos(np.clip(c,-1+1e-12,1-1e-12))
    sn=np.sqrt(np.maximum(1-c**2,1e-24))
    dom_dkx=np.sin(kx)/(2*sn); dom_dky=np.sin(ky)/(2*sn)
    D=Dreal(x,y)
    dDx=(Dreal(x+eh,y)-Dreal(x-eh,y))/(2*eh); dDy=(Dreal(x,y+eh)-Dreal(x,y-eh))/(2*eh)
    return om,D,dom_dkx,dom_dky,dDx,dDy
def rhs(t,Y):
    n=Y.size//4; x,y,kx,ky=Y.reshape(4,n)
    om,D,a,bb,dDx,dDy=Hfun_grad(x,y,kx,ky)
    return np.concatenate([a/D,bb/D,om*dDx/D**2,om*dDy/D**2])
ns=600; rs=np.random.default_rng(3)
X=np.concatenate([rs.normal(x0,sx,ns),rs.normal(y0,sy,ns),rs.normal(k0,1/(2*sx),ns),rs.normal(0,1/(2*sy),ns)])
sol=solve_ivp(rhs,[0,tB],X,t_eval=[tA,tB],rtol=1e-9,atol=1e-9,method='DOP853')
def cm(col): 
    Y=sol.y[:,col].reshape(4,ns); return Y[0].mean(),Y[1].mean()
(xa,ya),(xb,yb)=cm(0),cm(1)
slope_rays=(yb-ya)/(xb-xa)
# single central ray
X1=np.array([x0,y0,k0,0.0]); sol1=solve_ivp(rhs,[0,tB],X1,t_eval=[tA,tB],rtol=1e-11,atol=1e-11,method='DOP853')
sl1=(sol1.y[1,1]-sol1.y[1,0])/(sol1.y[0,1]-sol1.y[0,0])
# first-order continuum K prediction for imposed profile
if prof=='1/r':
    aN=2*Mmass*b/(b**2+EPS**2)
else:
    aN=None
res=dict(k0=k0,sx=sx,sy=sy,profile=prof,b=b,SC=SC,dither=dith,M=Mmass,slope_walk=float(slope_walk),slope_rays_ensemble=float(slope_rays),slope_central_ray=float(sl1),
         angle_walk=float(np.arctan(slope_walk)),angle_rays=float(np.arctan(slope_rays)),angle_central=float(np.arctan(sl1)),
         ratio_walk_over_ensemble=float(slope_walk/slope_rays),aN_first_order=aN,
         refl_fraction=rec[('refl',tB)],norm=rec[('norm',tB)],centroids={str(k):v for k,v in rec.items() if not isinstance(k,tuple)})
print(json.dumps(res,indent=1))
json.dump(res,open('<local-path>'%(prof.replace('/',''),b,SC,dith,Mmass,k0,sy),'w'),indent=1)
