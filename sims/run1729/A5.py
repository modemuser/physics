import sys,json
sys.path.insert(0,"<local-path>")
from lib import *
x=sp.symbols('x')
# which N<=200 have Phi_30 | cox_N
p30=sp.Poly(sp.cyclotomic_poly(30,x),x)
print('N<=200 with Phi_30 | cox_N:',[N for N in range(9,201) if sp.div(sp.Poly(cox_poly(N),x),p30)[1].is_zero])
C=sp.Matrix(C8); Ci=C.inv()
F8,G8,T8=bip(C8); rho=[sp.Matrix(TH)]
for _ in range(29): rho.append(T8*rho[-1])
rs={}
for j,r in enumerate(rho): rs[tuple(r)]=j; rs[tuple(-r)]=j+15 if False else None
idx={tuple(r):j for j,r in enumerate(rho)}
for N in (68,):
    q=N-8; CN=cartan_N(N); _,_,T=bip(CN)
    P=sp.zeros(N,N); Tk=sp.eye(N)
    for c in reversed(p30.all_coeffs()):
        pass
    coeffs=list(reversed(p30.all_coeffs()))
    for c in coeffs: P+=c*Tk; Tk=T*Tk
    ker=P.nullspace(); K=sp.Matrix.hstack(*ker); r=K.shape[1]
    E=sp.zeros(8,r); Lk=sp.zeros(q,r)
    for c in range(r):
        e,a=decompose(list(K[:,c]),N)
        for i in range(8): E[i,c]=e[i]
        for i in range(q): Lk[i,c]=a[i]
    print('N',N,'pocket dim',r,'rank E',E.rank())
    Mx=(Lk*E.T)*((E*E.T).inv()); S=Ci*Mx.T
    ids=[idx.get(tuple(S[:,i])) for i in range(q)]
    print('shadow j (rho_j) or None:',ids)
    from collections import Counter
    print('count per rho_j:',sorted(Counter([i for i in ids if i is not None]).items()), 'None:',sum(1 for i in ids if i is None))
    val=((E.T*C*E).inv()*(Lk.T*Lk)).det(); print('Vp_pocket',val,' Vp_60 =',2**8*518400)
