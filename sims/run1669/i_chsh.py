import numpy as np, json
from scipy.optimize import minimize
sx=np.array([[0,1],[1,0]],complex); sy=np.array([[0,-1j],[1j,0]]); sz=np.diag([1,-1]).astype(complex)
def op(n): return n[0]*sx+n[1]*sy+n[2]*sz
def smax_horodecki(psi):
    rho=np.outer(psi,psi.conj()); P=[sx,sy,sz]
    T=np.array([[np.real(np.trace(rho@np.kron(P[i],P[j]))) for j in range(3)] for i in range(3)])
    w=np.sort(np.linalg.eigvalsh(T.T@T))[::-1]; return 2*np.sqrt(w[0]+w[1])
def chsh(x,psi):
    def n(t,p): return np.array([np.sin(t)*np.cos(p),np.sin(t)*np.sin(p),np.cos(t)])
    a1,a2,b1,b2=[op(n(x[2*i],x[2*i+1])) for i in range(4)]
    E=lambda A,B: np.real(psi.conj()@np.kron(A,B)@psi)
    return E(a1,b1)+E(a1,b2)+E(a2,b1)-E(a2,b2)
def smax_opt(psi,rng=np.random.default_rng(0)):
    best=0
    for _ in range(30):
        r=minimize(lambda x:-abs(chsh(x,psi)),rng.uniform(0,6.28,8),method='Nelder-Mead',options={'maxiter':4000,'xatol':1e-10,'fatol':1e-12})
        best=max(best,-r.fun)
    return best
up=np.array([1,0],complex); dn=np.array([0,1],complex)
states={'photon pair |--> (h=-1, both walkers aligned; CRY-622)':np.kron(dn,dn),
 'L(x)R plain product |+-> (h=0, triplet weight 1/2; CRY-622 says it fails as light)':np.kron(up,dn),
 'triplet m=0 (|+-> + |-+>)/sqrt2':(np.kron(up,dn)+np.kron(dn,up))/np.sqrt(2),
 'singlet (|+-> - |-+>)/sqrt2':(np.kron(up,dn)-np.kron(dn,up))/np.sqrt(2)}
SW=np.array([[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]],complex)
out={}
for k,psi in states.items():
    out[k]=dict(horodecki=float(smax_horodecki(psi)),optimised=float(smax_opt(psi)))
    print(k,out[k])
# meeting e^{-i m SWAP} acting on the product |+->  (Y taken as the bare swap of the two helicity labels; T1 ignored)
from scipy.linalg import expm
rows=[]
for m in np.linspace(0,np.pi/2,9):
    psi=expm(-1j*m*SW)@np.kron(up,dn)
    rows.append((float(m),float(smax_horodecki(psi)),float(2*np.sqrt(1+np.sin(2*m)**2))))
out['meeting_on_product']=rows
for r in rows: print(r)
json.dump(out,open('results_i.json','w'),indent=1)
