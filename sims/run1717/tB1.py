from lib17 import *
import json
rng=np.random.default_rng(31)
def commutant(f,nk=8,tol=1e-9):
    rows=[]
    for _ in range(nk):
        T=f(rng.uniform(-3,3,3)); rows.append(np.kron(np.eye(8),T.T)-np.kron(T,np.eye(8)))
    M=np.vstack(rows); u,s,vh=np.linalg.svd(M); nd=int((s<tol).sum())
    return [v.reshape(8,8) for v in vh[len(s)-nd:]] if nd else [], s
def analyse(name,f):
    Z,s=commutant(f)
    d=len(Z); print(name,'k-independent real commutant dim',d)
    info=dict(dim=d)
    if d>=2:
        # random element, eigenvalues
        r=np.random.default_rng(0); X=sum(r.normal()*z for z in Z)
        ev=np.linalg.eigvals(X); info['generic elt eigenvalue multiset (rounded)']=sorted(set(np.round(ev,4).tolist()),key=lambda z:(z.real,z.imag))[:6] if False else None
        # find J with J^2=-1 in span: solve least squares J=sum c z, J^2=-1 via nonlinear
        from scipy.optimize import least_squares
        Zs=np.array(Z)
        def res(c):
            J=np.tensordot(c,Zs,1); return (J@J+I8).ravel()
        best=1e9
        for t in range(40):
            c0=np.random.default_rng(t).normal(size=d)
            r=least_squares(res,c0); best=min(best,np.abs(r.fun).max())
        info['min max|J^2+1| in commutant (40 starts)']=best
        # square of unit
        # structure: is algebra closed; multiplication table dimension of span{z_i z_j}
        prods=np.array([ (a@b).ravel() for a in Z for b in Z]); rk=np.linalg.matrix_rank(np.vstack([prods,np.array([z.ravel() for z in Z])]),tol=1e-8)
        info['closed under product (rank of span incl products)']=int(rk)
        # centre dimension: elements commuting with all of Z
        M=np.vstack([np.kron(np.eye(8),z.T)-np.kron(z,np.eye(8)) for z in Z]); 
        # restrict to Z: coefficient vectors c with [sum c z, z_j]=0
        A=np.array([[ (Z[i]@Z[j]-Z[j]@Z[i]).ravel() for j in range(d)] for i in range(d)]) # i,j,64
        Mc=np.concatenate([A[:,j,:].T for j in range(d)],axis=0)  # (d*64, d)
        sc=np.linalg.svd(Mc,compute_uv=False); info['centre dim']=int((sc<1e-9).sum()) if len(sc)==d else d-len(sc)+int((sc<1e-9).sum())
        print('  ',info)
    return info
out={}
vers={'I xyz':lambda k:TI(k,(0,1,2)),'I zyx':lambda k:TI(k,(2,1,0)),'V1 n=x':lambda k:V1(0,k),
 'II xyz d0':lambda k:TII(k,(0,1,2),0),'II xyz d1':lambda k:TII(k,(0,1,2),1),'II xyz d2':lambda k:TII(k,(0,1,2),2),
 'II zyx d0':lambda k:TII(k,(2,1,0),0),'II zyx d1':lambda k:TII(k,(2,1,0),1),'II zyx d2':lambda k:TII(k,(2,1,0),2)}
for nm,f in vers.items(): out[nm]=analyse(nm,f)
json.dump(out,open('tB1_results.json','w'),indent=1,default=str)
