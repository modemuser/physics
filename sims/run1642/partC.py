import numpy as np, sympy as sp, json, itertools, random
from math import log, sqrt
OUT={}
def cartan(N):
    A=np.zeros((N,N),dtype=object)
    for i in range(N): A[i,i]=2
    def e(a,b): A[a-1,b-1]=-1; A[b-1,a-1]=-1
    e(1,3); e(2,4)
    for i in range(3,N): e(i,i+1)
    return A
def refl(A,i):
    N=len(A); S=np.eye(N,dtype=object)
    for j in range(N): S[i-1,j]-=A[i-1,j]   # x -> x - (A x)_i e_i  => row i: x_i - (Ax)_i
    return S
def turn(N):
    A=cartan(N)
    Fn=[2,3]+list(range(5,N+1,2)); Gn=[1,4]+list(range(6,N+1,2))
    # node colouring: 1:G,3:F,4:G,2:F,5:F,6:G,7:F,... check bipartite
    for a in range(N):
        for b in range(N):
            if A[a,b]==-1:
                assert ((a+1) in Fn)!=((b+1) in Fn),(a+1,b+1)
    F=np.eye(N,dtype=object)
    for i in Fn: F=F.dot(refl(A,i))
    Gm=np.eye(N,dtype=object)
    for i in Gn: Gm=Gm.dot(refl(A,i))
    return A,Gm.dot(F)
def mat(A): return sp.Matrix(A.tolist())
def perp_basis(A,N):
    A8=sp.Matrix(A[:8,:].tolist())
    ns=A8.nullspace()
    B=[]
    for v in ns:
        den=sp.ilcm(*[sp.Rational(x).q for x in v]); B.append([int(x*den) for x in v])
    return B
def run(N,starts,K=60):
    A,T=turn(N); As=mat(A); Ts=mat(T)
    res={'N':N}
    x=sp.symbols('x'); cp=sp.factor((Ts.charpoly(x)).as_expr()); res['charpoly']=str(cp)
    ev=[complex(z) for z in sp.Poly(Ts.charpoly(x).as_expr(),x).nroots(n=20)]
    lam=max(abs(z) for z in ev); res['lambda']=lam; res['dbl_turns']=log(2)/log(lam) if lam>1.0000001 else None
    A8=sp.Matrix(A[:8,:8].tolist()); A8i=A8.inv()
    if N>8:
        B=perp_basis(A,N); Bm=sp.Matrix(B).T  # N x r
        P=Bm.T*As*Bm
        # shortest timelike w
        r=P.shape[0] if N>9 else 0
    wts=None
    if N>=10:
        best=None
        rr=range(-3,4)
        for c in itertools.product(rr,repeat=len(B)):
            if not any(c): continue
            cv=sp.Matrix(c); n=(cv.T*P*cv)[0]
            if n<0 and (best is None or n>best[0]): best=(n,c)
        wn,wc=best; w=Bm*sp.Matrix(wc); res['w_norm']=int(wn)
        Pinv=P.inv()
    Tmat=np.array(Ts.tolist(),dtype=object)
    res['orbits']={}
    for name,x0 in starts(N).items():
        xk=np.array(x0,dtype=object); rows=[]
        Q0=int(xk.dot(A.dot(xk)))
        for k in range(K+1):
            Ax=A.dot(xk)
            Qk=int(xk.dot(Ax))
            row={'k':k,'maxcoord':int(max(abs(int(c)) for c in xk)),'Q':Qk}
            if N>=8:
                c=A8i*sp.Matrix([int(Ax[i]) for i in range(8)])  # e8-part coefficients
                e2=int((c.T*A8*c)[0]); row['e8norm2']=e2
                if N>=10:
                    row['perpnorm2']=Qk-e2
                    pv=sp.Matrix([int(a) for a in xk])-sp.Matrix(list(c)+[0]*(N-8))
                    pw=(pv.T*As*w)[0]
                    # t = -(p.w)/|w.w|  (coefficient of w), space part^2
                    tcoef=sp.Rational(-pw,1)/(-wn)  # p = t w + p_s, p.w = t w.w -> t = p.w / w.w
                    tcoef=sp.Rational(pw,wn)
                    t=float(tcoef)*sqrt(-wn)  # proper time coordinate (rest frame)
                    ps2=float(Qk-e2)+t*t
                    row['t']=t; row['space']=sqrt(max(ps2,0.0))
            rows.append(row)
            xk=Tmat.dot(xk)
        res['orbits'][name]={'Q0':Q0,'rows':rows}
    return res
def starts(N):
    d={}
    for j in (1,N):
        v=[0]*N; v[j-1]=1; d['alpha%d'%j]=v
    v=[0]*N; v[8 if N>8 else 7]=1; d['alpha%d'%(9 if N>8 else 8)]=v
    random.seed(1); d['random']=[random.randint(-2,3) for _ in range(N)]
    return d
for N in (8,9,10,11,12):
    r=run(N,starts,K=60 if N>=10 else 40)
    OUT['E%d'%N]=r
    print('E%d'%N,'lambda',r['lambda'],'charpoly',r['charpoly'])
    for name,o in r['orbits'].items():
        rr=o['rows']
        def g(k,f): return rr[k].get(f)
        ks=[0,10,20,30,40,60] if N>=10 else [0,10,20,30,40]
        print(' ',name,'Q0',o['Q0'])
        for k in ks:
            if k<len(rr): print('    k=%d'%k,{f:(round(v,4) if isinstance(v,float) else v) for f,v in rr[k].items() if f!='k'})
        if N>=10:
            k1,k2=40,60
            for f in ('maxcoord','t','space'):
                a,b=rr[k1][f],rr[k2][f]
                print('    growth per turn of',f,'over k=40..60:', (b/a)**(1/20) if a else None)
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
