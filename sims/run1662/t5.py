import sys; sys.path.insert(0,'<local-path>')
import numpy as np, itertools, json, scipy.linalg as sl
from scipy.special import ive
from scipy.integrate import quad
R_={}
def links(D):
    q=2*D; v=np.zeros((q,D),int)
    for i in range(D): v[i,i]=1; v[D+i,i]=-1
    rev=np.array([(l+D)%q for l in range(q)]); return q,v,rev
def Sg(q): return 2.0*np.ones((q,q))/q-np.eye(q)
def Ub(p,D,kind):
    q,v,rev=links(D); S=Sg(q); U=np.zeros((q,q),complex)
    for l in range(q):
        row=l if kind=='moving' else rev[l]
        U[row,:]=np.exp(-1j*np.dot(p,v[l]))*S[l,:]
    return U
def torus_average(N,D,kind,l0=0,comp=None):
    """exact time-averaged probability at the origin place for a start on link l0 at the origin, on the torus N^D (exact eigenprojectors grouped by eigenvalue)"""
    q,v,rev=links(D)
    ps=(2*np.pi/N)*np.array(list(itertools.product(range(N),repeat=D)))
    lam=[];vec=[]
    for p in ps:
        U=Ub(p,D,kind); T,Z=sl.schur(U,output='complex'); lv=np.diag(T)
        for j in range(q):
            lam.append(np.angle(lv[j])); vec.append(Z[:,j]*np.conj(Z[l0,j]))   # P e_l0 component: v_j (v_j^dag e_l0)
    lam=np.array(lam); vec=np.array(vec)
    order=np.argsort(lam); lam=lam[order]; vec=vec[order]
    # cluster on the circle
    tot=0.0; i=0; n=len(lam); comps=np.zeros(q)
    cl=[]; start=0
    for i in range(1,n+1):
        if i==n or lam[i]-lam[i-1]>1e-9:
            cl.append((start,i)); start=i
    # merge wrap-around cluster (angles near -pi and pi)
    if len(cl)>1 and (lam[0]+2*np.pi-lam[-1])<1e-9:
        a=cl.pop(0); b=cl.pop(); cl.append((b[0],n)); cl.append((0,a[1])) ; merged=True
    out=0.0; outc=np.zeros(q)
    # handle wrap by explicit grouping of the two pieces
    groups=[]
    for (a,b) in cl: groups.append(list(range(a,b)))
    # if wrap-merge happened the last two groups are the same eigenvalue: combine
    if len(cl)>1 and (lam[0]+2*np.pi-lam[-1])<1e-9:
        g2=groups.pop(); g1=groups.pop(); groups.append(g1+g2)
    for g in groups:
        s=vec[g].sum(0)/N**D
        out+=np.sum(abs(s)**2); outc+=abs(s)**2
    return float(out),outc
if __name__=='__main__':
    # (1) Z^2 calibration, moving shift: component probabilities at N odd, formula for R comp
    form=lambda N:1/8+5/(4*N**2)-2/N**3+5/(4*N**4)
    cal=[]
    for N in (5,7,9,11,21,31):
        tot,c=torus_average(N,2,'moving',l0=0)
        cal.append((N,tot,c.tolist(),form(N)))
        print('Z2 moving N=%d total=%.8f comps=%s  published R-comp formula=%.8f'%(N,tot,np.round(c,6),form(N)),flush=True)
    R_['Z2 moving-shift torus, start on link 0: (N, total origin prob, comps (links), published R-comp formula)']=cal
    print('published N->inf: ',0.5+3/np.pi**2-2/np.pi, ' comps R,L,U,D:',1/8,1/8+2/np.pi**2-1/np.pi,1/8+1/(2*np.pi**2)-1/(2*np.pi))
    json.dump(R_,open('results_t5a.json','w'),indent=1)
