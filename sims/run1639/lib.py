"""run1639 shared code: link lattices for d = 1,2,3 (E10,E11,E12)."""
import itertools, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as spl
def links(d):
    fw=[tuple(1 if j==i else 0 for j in range(d)) for i in range(d)]+[tuple([-1]*d)]
    bw=[tuple(-x for x in v) for v in fw]
    return np.array(fw+bw)             # (q,d) lattice coords
def geom(d):
    G=np.eye(d)-np.ones((d,d))/(d+1)   # s_i.s_j for i,j<=d
    B=np.linalg.cholesky(G)            # rows? G = B B^T ; columns of B^T are s_i : s_i = B[i,:]
    S=B                                # S[i] = physical vector of lattice basis i
    return G,S
def rev(d): q=2*(d+1); return np.array([(l+d+1)%q for l in range(q)])
def Smat(d):
    q=2*(d+1); return 2.0/q*np.ones((q,q))-np.eye(q)
def Pmat(d): return Smat(d)**2
def rho_s(d): return np.sqrt(d+1.0)
def Dcoef(d): return 1.0/(2*d*(d+1))
Omega={1:2.0,2:2*np.pi,3:4*np.pi}
def phys(d,coords):
    G,S=geom(d); return coords@S
def ball_sites(d,R):
    """integer lattice points with physical radius < R"""
    n=int(np.ceil(R/ (np.sqrt(d/(d+1.0))*0.5)))+3
    rng=range(-n,n+1)
    pts=np.array(list(itertools.product(rng,repeat=d)))
    r=np.linalg.norm(phys(d,pts),axis=1)
    return pts[r<R], r[r<R]
def static_solve(d,R,qm=1.0,T=1.0):
    """Tick walkers, stationary: arrivals A[y,k] on link k. Reservoir T/(2q) per link from outside.
    Body at origin: survival s=1-qm. Returns sites,r,A,body index,marks m, flux info."""
    q=2*(d+1); L=links(d); rv=rev(d); P=Pmat(d)
    pts,r=ball_sites(d,R)
    N=len(pts)
    key={tuple(p):i for i,p in enumerate(pts)}
    s=np.ones(N); b0=key[tuple([0]*d)]; s[b0]=1-qm
    rows=[];cols=[];vals=[];rhs=np.zeros(N*q)
    for i,p in enumerate(pts):
        for k in range(q):
            z=key.get(tuple(p+L[k]))
            row=i*q+k
            if z is None: rhs[row]=T/(2*q)
            else:
                # A(y,k) = O(z, rev k) = s_z sum_j P[rev k, j] A(z,j)
                for j in range(q):
                    rows.append(row); cols.append(z*q+j); vals.append(s[z]*P[rv[k],j])
    M=sp.csr_matrix((vals,(rows,cols)),shape=(N*q,N*q))
    A=spl.spsolve((sp.identity(N*q,format='csc')-M.tocsc()),rhs).reshape(N,q)
    In=A.sum(1); m=qm*In[b0]
    return dict(pts=pts,r=r,A=A,In=In,m=m,b0=b0,s=s,key=key,N=N)
def flux_through(d,sol,r0):
    """net tick flux outward through the sphere r0 (links crossing, interior->exterior minus exterior->interior), within the interior ball"""
    q=2*(d+1); L=links(d); rv=rev(d); P=Pmat(d)
    pts=sol['pts'];r=sol['r'];key=sol['key'];A=sol['A'];s=sol['s']
    O=s[:,None]*(A@P.T)      # O[y,l] = s_y sum_k P[l,k] A[y,k]
    f=0.0
    for i,p in enumerate(pts):
        if r[i]>=r0: continue
        for l in range(q):
            z=key.get(tuple(p+L[l]))
            if z is None: continue
            if r[z]>=r0: f+=O[i,l]-O[z,rv[l]]
    return f
def radial_profile(r,vals,edges):
    idx=np.digitize(r,edges)-1
    out=[];cnt=[]
    for i in range(len(edges)-1):
        m=idx==i
        out.append(vals[m].mean() if m.any() else np.nan); cnt.append(m.sum())
    return np.array(out),np.array(cnt)
