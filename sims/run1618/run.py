import numpy as np, itertools, json
from scipy.optimize import minimize, linprog
from scipy.spatial import ConvexHull
rng=np.random.default_rng(1)
R={}
s=0.5*np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],float)   # product +1
sm=-s
cube=np.array(list(itertools.product([.5,-.5],repeat=3)))
def D(k,V): return np.diag(np.exp(-1j*(V@k)))
def sphere(n):
    i=np.arange(n)+.5; ph=np.arccos(1-2*i/n); th=np.pi*(1+5**.5)*i
    return np.c_[np.cos(th)*np.sin(ph),np.sin(th)*np.sin(ph),np.cos(ph)]
def support(V,n): return (n@V.T).max(1)
def inradius(V):
    h=ConvexHull(V); return min(-h.equations[:,-1]) if True else 0
def randU(n):
    z=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); q,r=np.linalg.qr(z); return q*(np.diag(r)/abs(np.diag(r)))
# ---- 1. theorem check
def vg_fd(U,k,j,h=1e-6):
    out=[]
    for a in range(3):
        e=np.zeros(3);e[a]=h
        def ph(kk):
            w,v=np.linalg.eig(U(kk)); return np.angle(w),v
        p0,v0=ph(k); p1,_=ph(k+e); p2,_=ph(k-e)
        d=np.angle(np.exp(1j*(p1-p2)))/(2*h)
        out.append(-d[j])
    return np.array(out)
maxerr=0;maxviol=0;N=0
for trial in range(30):
    C=randU(4); k=rng.normal(size=3)
    U=lambda kk:D(kk,s)@C
    w,v=np.linalg.eig(U(k))
    # eig of unitary w/ distinct eigenvalues -> orthonormal
    for j in range(4):
        psi=v[:,j]/np.linalg.norm(v[:,j]); ph=np.angle(w[j])
        # match band j in finite difference: use perturbation tracking
        vg=[]
        for a in range(3):
            e=np.zeros(3);e[a]=1e-6
            vals=[]
            for sg in(1,-1):
                ww=np.angle(np.linalg.eigvals(U(k+sg*e)))
                i=np.argmin(abs(np.angle(np.exp(1j*(ww-ph)))));vals.append(ww[i])
            vg.append(-(vals[0]-vals[1])/2e-6)
        vg=np.array(vg)
        pred=(abs(C@psi)**2)@s
        maxerr=max(maxerr,np.abs(vg-pred).max()); N+=1
        n=sphere(300); maxviol=max(maxviol,(n@vg-support(s,n)).max())
R['thm_random_C_tetra']={'N':N,'max|vg - sum|Cpsi|^2 v|':maxerr,'max(n.vg-h(n))':maxviol}
# the walks of run 1615
def U4(k): return D(k,s)@(np.ones((4,4))/2-np.eye(4))
# 8-link: arrival on reverse link: Pi swaps corner c with -c
idx=[next(j for j in range(8) if np.allclose(cube[j],-cube[i])) for i in range(8)]
Pi=np.zeros((8,8));
for i in range(8): Pi[idx[i],i]=1
C8=Pi@(np.ones((8,8))/4-np.eye(8))
def U8(k): return D(k,cube)@C8
def Uspin(k):
    sx=np.array([[0,1],[1,0]]);sy=np.array([[0,-1j],[1j,0]]);sz=np.diag([1,-1])
    ex=lambda a,sg,kk: np.cos(kk/2)*np.eye(2)+1j*np.sin(kk/2)*sg
    return ex(0,sz,k[2])@ex(0,sy,k[1])@ex(0,sx,k[0])
def bandspeeds(U,k,h=1e-6):
    w0=np.angle(np.linalg.eigvals(U(k))); out=[]
    for ph in w0:
        vg=[]
        for a in range(3):
            e=np.zeros(3);e[a]=h;vals=[]
            for sg in(1,-1):
                ww=np.angle(np.linalg.eigvals(U(k+sg*e)));i=np.argmin(abs(np.angle(np.exp(1j*(ww-ph)))));vals.append(ww[i])
            vg.append(-np.angle(np.exp(1j*(vals[0]-vals[1])))/(2*h))
        out.append(vg)
    return np.array(out)
chk={}
for name,U,V in(('grover4',U4,s),('old8',U8,cube),('spin',Uspin,cube)):
    mv=-9;mx=0
    for t in range(200):
        k=rng.uniform(-np.pi,np.pi,3)*2
        for vg in bandspeeds(U,k):
            n=sphere(200); mv=max(mv,(n@vg-support(V,n)).max()); mx=max(mx,np.linalg.norm(vg))
    chk[name]={'max(n.vg-h(n))':mv,'max|vg| sampled':mx}
R['walks_bound_check']=chk
# ---- 2. eight-link: speed at small k, max over BZ
def vg_old(k,h=1e-7):
    # cos w = C(k)
    f=lambda k:np.arccos(np.prod(np.cos(k/2)))
    g=[]
    for a in range(3):
        e=np.zeros(3);e[a]=h;g.append((f(k+e)-f(k-e))/(2*h))
    return np.array(g)
sm_=[]
for n in sphere(20):
    k=1e-3*n; sm_.append(np.linalg.norm(vg_old(k)))
R['old8_small_k_speed']={'min':min(sm_),'max':max(sm_)}
# analytic gradient on BZ grid
g=np.linspace(-np.pi,np.pi,121)*2   # kx/2 in [-pi,pi]... k in [-2pi,2pi]: BZ of bcc-like; cover
best=(0,None);bestdir=None
K=np.array(np.meshgrid(g,g,g,indexing='ij')).reshape(3,-1).T
a=K/2; c=np.cos(a);sn=np.sin(a); C_=c.prod(1); 
sw=np.sqrt(np.maximum(1-C_**2,1e-30))
grad=np.stack([-0.5*sn[:,0]*c[:,1]*c[:,2],-0.5*c[:,0]*sn[:,1]*c[:,2],-0.5*c[:,0]*c[:,1]*sn[:,2]],1)
v=grad/sw[:,None]   # w=arccos C -> dw/dk = -grad C / sin w
sp=np.linalg.norm(v,axis=1); i=np.argmax(sp)
R['old8_BZ_max_speed']={'max':sp[i],'k':K[i].tolist(),'dir_of_v':(v[i]/sp[i]).tolist(),'sqrt3/2':3**.5/2,'max_axis_comp':np.abs(v).max()}
# sup along body diagonal k=q(1,1,1)
q=np.linspace(1e-4,2*np.pi-1e-4,200001); c3=np.cos(q/2)**3; 
vd=np.sqrt(3)*0.5*(3*np.cos(q/2)**2*np.sin(q/2)*.5)/np.sqrt(1-c3**2)/np.sqrt(3)*np.sqrt(3)
vd=np.abs(3*np.cos(q/2)**2*np.sin(q/2)*0.5/np.sqrt(1-c3**2))*np.sqrt(3)/np.sqrt(3)  # |grad| = sqrt3 * partial
R['old8_diag_speed_sup']={'sup |v| along (111)':float((np.sqrt(3)*0.5*np.cos(q/2)**2*np.sin(q/2)/np.sqrt(1-c3**2)).max())}
# ---- 3. tetra: isotropic cone search
def Mmat(W,V,n):  # W (N x m) isometry; V (j,3) link vectors, internal dim r
    r=W.shape[0]//V.shape[0]
    d=np.repeat(V@n,r)   # internal index fastest
    return W.conj().T@(d[:,None]*W)
Ns=sphere(120)
def aniso(Mfun):
    E=np.array([np.linalg.eigvalsh(Mfun(n)) for n in Ns]); c=np.abs(E).max()
    return E.std(0).max(),E.mean(0),c
# analytic construction
sig=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1]).astype(complex)]
u=s/np.linalg.norm(s,axis=1)[:,None]
def spinor(uv):
    th=np.arccos(uv[2]);ph=np.arctan2(uv[1],uv[0]);return np.array([np.cos(th/2),np.exp(1j*ph)*np.sin(th/2)])
W=np.array([spinor(uj)/np.sqrt(2) for uj in u])
Pw=W@W.conj().T
Cexact=Pw+np.exp(1.3j)*(np.eye(4)-Pw)
R['tetra_weyl_construction']={'WdagW_err':float(np.abs(W.conj().T@W-np.eye(2)).max())}
st,mean,cc=aniso(lambda n:Mmat(W,s,n)); R['tetra_weyl_construction'].update({'aniso_std':st,'eig_mean':mean.tolist(),'c':cc,'sqrt3/6':3**.5/6})
# direct check on U(k)=D C near 0
sp_=[]
for n in sphere(40):
    for eps in (1e-4,):
        w=np.angle(np.linalg.eigvals(D(eps*n,s)@Cexact)); sp_.append(np.sort(w)[:])
sp_=np.array(sp_)
ph=np.exp(1j*0)  # bands near 0 : the two eigenphases with |w|<0.5
vals=[abs(x)[abs(x)<0.5]/1e-4 for x in sp_]
R['tetra_weyl_construction']['|omega|/|k| of the two bands near 0, min..max over 40 dirs']=[float(min(v.min() for v in vals)),float(max(v.max() for v in vals))]
# other two bands (near phase 1.3)
vals2=[abs(np.angle(np.exp(-1.3j)*np.exp(1j*x)))[abs(np.angle(np.exp(-1.3j)*np.exp(1j*x)))<0.5]/1e-4 for x in sp_]
R['tetra_weyl_construction']['other two bands |dw|/|k| min..max']=[float(min(v.min() for v in vals2)),float(max(v.max() for v in vals2))]
# group-velocity bound check on the cone: speed sqrt3/6 inside tetra inradius
# Grover (symmetric) anisotropy for reference: bands near pi
Mg=[]
for n in Ns[:60]:
    w=np.angle(np.linalg.eigvals(D(1e-4*n,s)@(np.ones((4,4))/2-np.eye(4))));
    Mg.append(np.sort(np.abs(np.angle(np.exp(1j*w)*(-1)))/1e-4))
Mg=np.array(Mg); R['grover4_small_k_speeds_min_max_per_sorted_band']=[Mg.min(0).tolist(),Mg.max(0).tolist()]
# numeric search over W for m=2,3 (internal 1), and internal 2 (N=8)
def search(V,r,m,trials=40):
    N=len(V)*r; best=None
    def unpack(x):
        A=(x[:N*m]+1j*x[N*m:]).reshape(N,m); q,_=np.linalg.qr(A); return q
    def cost(x):
        Wm=unpack(x); E=np.array([np.linalg.eigvalsh(Mmat(Wm,V,n)) for n in Ns[:50]])
        c=np.abs(E).max(); return E.std(0).sum()**2/(c**2+1e-12)+ 50*max(0,0.05-c)**2*100
    res=[]
    for t in range(trials):
        x0=rng.normal(size=2*N*m); r_=minimize(cost,x0,method='BFGS',options={'maxiter':300})
        Wm=unpack(r_.x); st,mean,c=aniso(lambda n:Mmat(Wm,V,n)); res.append((r_.fun,st,c,np.sort(mean)))
    res.sort(key=lambda t:t[0]); return res
out={}
for (r,m) in ((1,2),(1,3),(1,1),(2,2),(2,3),(2,4)):
    res=search(s,r,m,trials=12 if r==1 else 8)
    good=[x for x in res if x[1]<1e-3 and x[2]>0.05]
    out[f'tetra internal={r} m={m}']={'best_cost':res[0][0],'best_std':res[0][1],'best_c':res[0][2],'n_isotropic_found':len(good),'c_of_isotropic':sorted(round(float(x[2]),4) for x in good),'inradius':3**.5/6}
R['tetra_search_k0=0_degenerate_cluster']=out
# ---- 4. alternating
Vp=s
def Malt(P,Ce,n):
    Vn=np.diag(Vp@n); return P.conj().T@(-Vn+Ce.conj().T@Vn@Ce)@P
Cg=np.ones((4,4))/2-np.eye(4)
E=np.array([np.linalg.eigvalsh(Malt(np.eye(4),Cg,n)) for n in Ns])/2   # per tick
R['alt_grover']={'per-tick speeds eig(n) range':[E.min(0).tolist(),E.max(0).tolist()]}
def unpackU(x,N=4):
    A=(x[:N*N]+1j*x[N*N:2*N*N]).reshape(N,N); q,_=np.linalg.qr(A); return q
def searchalt(m,trials=15):
    res=[]
    def parts(x):
        Q=unpackU(x[:32]);Ce=unpackU(x[32:64]);return Q[:,:m],Ce
    def cost(x):
        P,Ce=parts(x);E=np.array([np.linalg.eigvalsh(Malt(P,Ce,n)) for n in Ns[:50]]);c=np.abs(E).max()
        return E.std(0).sum()**2/(c**2+1e-12)+5000*max(0,0.05-c)**2
    for t in range(trials):
        r_=minimize(cost,rng.normal(size=64),method='BFGS',options={'maxiter':300})
        P,Ce=parts(r_.x);E=np.array([np.linalg.eigvalsh(Malt(P,Ce,n)) for n in Ns]);res.append((r_.fun,E.std(0).max(),np.abs(E).max()/2))
    res.sort(key=lambda t:t[0]);return res
alt={}
for m in(2,3,4):
    res=searchalt(m); good=[x for x in res if x[1]<1e-3 and x[2]>0.025]
    alt[f'm={m}']={'best':res[0],'isotropic_c_per_tick':sorted(round(float(x[2]),4) for x in good)}
R['alt_search']=alt
# cuboctahedron
Vc=np.array([(a,b,0) for a in(.5,-.5) for b in(.5,-.5)]+[(a,0,b) for a in(.5,-.5) for b in(.5,-.5)]+[(0,a,b) for a in(.5,-.5) for b in(.5,-.5)])
R['alt_polytope']={'minkowski_sum_/2 inradius':inradius(Vc),'cube inradius':inradius(cube),'tetra inradius':inradius(s),'sqrt3/6':3**.5/6}
# ---- 5. simplices
def simplex(d):
    E=np.eye(d+1)-1/(d+1); u,sv,vt=np.linalg.svd(E); B=vt[:d]; V=E@B.T
    return V/np.linalg.norm(V[0])*np.sqrt(d/(d+1))
tab=[]
for d in range(1,9):
    V=simplex(d); Rr=np.linalg.norm(V[0])
    inr=min(-ConvexHull(V).equations[:,-1]) if d>1 else Rr
    # min half-width
    def hw(x):
        n=x/np.linalg.norm(x);p=V@n;return (p.max()-p.min())/2
    best=min(minimize(hw,rng.normal(size=d),method='Nelder-Mead',options={'xatol':1e-10,'fatol':1e-13,'maxiter':4000}).fun for _ in range(60))
    pred=1/np.sqrt(d) if d%2==1 else (d+1)/(d*np.sqrt(d+2))
    tab.append({'d':d,'|s|':Rr,'simplex c/|s|':inr/Rr,'1/d':1/d,'simplex+mirror c/|s|':best/Rr,'closed form':pred})
R['simplex_table']=tab
json.dump(R,open('results.json','w'),indent=1,default=float)
print(json.dumps(R,indent=1,default=float))
