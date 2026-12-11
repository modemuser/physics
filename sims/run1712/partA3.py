import sys; sys.path.insert(0,"<local-path>")
from l12 import *
x=sp.symbols('x')
def int_kernel(K):
    n=K.rows; A=sp.Matrix.hstack(K.T, sp.eye(K.cols)).tolist(); rows=len(A); piv=0
    for c in range(n):
        while True:
            nz=[r for r in range(piv,rows) if A[r][c]!=0]
            if not nz: break
            r0=min(nz,key=lambda r:abs(A[r][c])); A[piv],A[r0]=A[r0],A[piv]; done=True
            for r in range(piv+1,rows):
                if A[r][c]!=0:
                    q=A[r][c]//A[piv][c]; A[r]=[a-q*b for a,b in zip(A[r],A[piv])]
                    if A[r][c]!=0: done=False
            if done: piv+=1; break
    return sp.Matrix([row[n:] for row in A if all(v==0 for v in row[:n])])
rows=[]
for N in list(range(9,31))+[38,61]:
    C=cartan_N(N); Fm,Gm,T=bip(C)
    cp=sp.Poly(sp.Matrix(T).charpoly(x).as_expr(),x)
    for (fac,mult) in sp.factor_list(cp.as_expr())[1]:
        fp=sp.Poly(fac,x)
        # cyclotomic?
        d=None
        for dd in range(2,70):
            if sp.Poly(sp.cyclotomic_poly(dd,x),x)==fp: d=dd;break
        if d is None or d<3 or mult!=1: continue
        K=sp.Matrix(polyM([int(c) for c in fp.all_coeffs()],T))
        q,r=sp.div(cp,fp)
        R=abs(int(sp.resultant(fac,q.as_expr(),x)))
        if fp.degree()>10: 
            Dstr="skip"; D=None
        else:
            Bk=int_kernel(K); D=int((Bk*sp.Matrix(C)*Bk.T).det())
        phi1=int(fp.eval(1))
        ok = (D==phi1*R) if D is not None else None
        rows.append((N,d,D,R,phi1,ok)); print(N,"Phi",d,"D",D,"Res",R,"Phi(1)",phi1,"D==Phi(1)*Res:",ok,flush=True)
