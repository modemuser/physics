from lib import *
import json
x=sp.symbols('x')
C=sp.Matrix(C8)
vp=json.load(open('<local-path>'))
rows=[]
for N in range(9,41):
    q=N-8; CN=cartan_N(N); _,_,T=bip(CN); CNm=sp.Matrix(CN)
    cp=sp.factor_list(sp.Poly(cox_poly(N),x))
    for f,mult in cp[1]:
        d=next((d for d in range(1,200) if sp.Poly(sp.cyclotomic_poly(d,x),x) in (f,-f)),None)
        if d is None or d==1: continue
        P=sp.Poly(sp.cyclotomic_poly(d,x),x); M=sp.zeros(N,N)
        for k,c in enumerate(reversed(P.all_coeffs())): M+=c*(T**k)
        ker=M.nullspace()
        if not ker: continue
        # integer basis: clear denominators (not saturated; fine for volume ratios? we use form-relative so independent of basis)
        K=sp.Matrix.hstack(*ker); r=K.shape[1]
        E=sp.zeros(8,r); Lk=sp.zeros(q,r)
        for c in range(r):
            e,a=decompose(list(K[:,c]),N)
            for i in range(8): E[i,c]=e[i]
            for i in range(q): Lk[i,c]=a[i]
        if E.rank()<r: continue
        A=(E.T*C*E); B=Lk.T*Lk
        val=(A.inv()*B).det()
        # also pocket's own form: det/ratio
        G=K.T*CNm*K
        val2=(G.inv()*B).det()
        k=q
        rows.append((N,d,r,str(val),str(val2),vp.get(str(k))))
        print(N,d,'rank',r,'Vp_pocket(E8 form on E8 part)=',val,' (pocket own form)=',val2,'  Vp_%d='%k,vp.get(str(k)),flush=True)
