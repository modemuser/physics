from lib import *
import json
x=sp.symbols('x')
C=sp.Matrix(C8); Ci=C.inv()
F8,G8,T8=bip(C8)
th=sp.Matrix(TH); rho=[th]
for _ in range(29): rho.append(T8*rho[-1])
rs={}
for j,r in enumerate(rho): rs[tuple(r)]=j; rs[tuple(-r)]=-j-100
def nm(s):
    r=rs.get(tuple(s))
    return None if r is None else (r if r>=0 else -(-r-100)*1j)
res={}
for N in range(9,41):
    q=N-8; CN=cartan_N(N); _,_,T=bip(CN)
    cp=sp.factor_list(sp.Poly(cox_poly(N),x))
    cyc=[]
    for f,mult in cp[1]:
        for d in range(1,200):
            if sp.Poly(sp.cyclotomic_poly(d,x),x)==f or sp.Poly(sp.cyclotomic_poly(d,x),x)==-f:
                cyc.append((d,mult)); break
    for d,mult in cyc:
        if d in (1,2): pass
        P=sp.Poly(sp.cyclotomic_poly(d,x),x)
        M=sp.zeros(N,N)
        # P(T)
        for k,c in enumerate(reversed(P.all_coeffs())): M+= c*(T**k)
        ker=M.nullspace()
        if not ker: continue
        # saturate: use Smith? use integer kernel basis via sympy rref -> basis of Q-span; compute graph test
        K=sp.Matrix.hstack(*ker)   # N x r
        E=sp.zeros(8,K.shape[1]); Lk=sp.zeros(q,K.shape[1])
        for c in range(K.shape[1]):
            e,a=decompose(list(K[:,c]),N)
            for i in range(8): E[i,c]=e[i]
            for i in range(q): Lk[i,c]=a[i]
        rE=E.rank(); rK=K.shape[1]
        graph = (rE==rK)
        info=dict(N=N,q=q,d=d,mult=mult,dim=rK,rankE=rE,graph=graph)
        if graph:
            # Lk = Mx E  -> Mx = Lk E^+ ; solve via least squares exact: Mx*E=Lk
            Mx=(Lk*E.T)*((E*E.T).pinv()) if rE==8 else None
            if rE==8:
                S=Ci*Mx.T  # column i = s_i
                info['s_idx']=[nm(S[:,i]) for i in range(q)]
        res[(N,d)]=info
        print(info,flush=True)
