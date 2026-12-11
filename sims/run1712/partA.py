import sys; sys.path.insert(0,"<local-path>")
from l12 import *
import pickle
out = {}
x = sp.symbols('x')
for N,h in RUNGS:
    P = pocket(N,h); S = Smatrix(P)
    # saturated integer basis of pocket
    B = P["B"]; 
    from sympy.polys.matrices import DomainMatrix
    # integer saturation: kernel of Phi_h(T) over Z -> use sympy smith? use LLL-free: clear denominators then saturate via HNF of nullspace
    den = sp.ilcm(*[sp.Rational(v).q for v in B]) 
    Bz = (B*den).applyfunc(sp.Integer)
    # saturate: lattice = Q-span ∩ Z^N. compute via kernel of integer matrix K=Phi_h(T) over Z: use nullspace of K then saturate with Smith: simple method: 
    K = sp.Matrix(polyM(cyc(h), P["T"]))
    # saturate Bz rows: repeat divide by gcd using HNF of Bz and finding lattice L'=(Bz Q-span) ∩ Z^N by solving with Smith normal form
    from sympy.matrices.normalforms import smith_normal_form
    # use pari-free approach: kernel lattice basis from extended HNF of K^T
    def int_kernel(K):
        n = K.rows
        A = sp.Matrix.hstack(K.T, sp.eye(K.cols))  # rows: [K^T row | I]
        # row reduce over Z on the first n columns
        A = A.tolist(); rows=len(A); piv=0
        for c in range(n):
            while True:
                nz=[r for r in range(piv,rows) if A[r][c]!=0]
                if not nz: break
                r0=min(nz,key=lambda r:abs(A[r][c])); A[piv],A[r0]=A[r0],A[piv]
                done=True
                for r in range(piv+1,rows):
                    if A[r][c]!=0:
                        q=A[r][c]//A[piv][c]
                        A[r]=[a-q*b for a,b in zip(A[r],A[piv])]
                        if A[r][c]!=0: done=False
                if done: piv+=1; break
        ker=[row[n:] for row in A if all(v==0 for v in row[:n])]
        return sp.Matrix(ker)
    Bk = int_kernel(K)
    G = Bk*P["C"]*Bk.T
    D = G.det()
    # shadow: orthogonal projection on nodes 1..8: gram of E8 part
    # E8-part of vector v: P_E8 v = (v[:8] + coefficients...) in E8 root coords: solve C8 e = (C v)[:8]
    Cv = (Bk*P["C"])[:, :8]          # rows: <v, e_i>
    E8part = Cv*Cm8.inv()            # coords of projection in simple roots (rows)
    Gsh = E8part*Cm8*E8part.T
    shd = Gsh.det()
    rk, pd = pdet(S*Cm8.inv()*sp.eye(8)) if False else (None,None)
    # S as form; relative to E8 form: eigenvalues of Cm8^-1 S
    Mrel = Cm8.inv()*S
    rk, pdv = pdet(Mrel)
    dens = sp.ilcm(*[sp.Rational(v).q for v in S])
    out[N] = dict(h=h, rank=Bk.rows, D=int(D), Dfac=sp.factorint(int(D)), shadow=str(shd), shfac=sp.factorint(sp.Rational(shd).p) if shd!=0 else None,
                  ratio=str(sp.Rational(D)/sp.Rational(shd)) if shd!=0 else None, rankS=rk, pdetS=str(pdv), den=int(dens),
                  pdetfac=(sp.factorint(sp.Rational(pdv).p), sp.factorint(sp.Rational(pdv).q)),
                  S=[[str(v) for v in S.row(i)] for i in range(8)])
    print(N,h,out[N]["rank"],"D",D,out[N]["Dfac"],"shadow",shd,"pdetS",pdv,out[N]["pdetfac"],"den",dens,flush=True)
json.dump(out,open("partA.json","w"),indent=1,default=str)
