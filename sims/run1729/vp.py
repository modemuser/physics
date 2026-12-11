# exact Vp_k for days of a finite root system given Cartan matrix and Coxeter element
import sys
sys.path.insert(0,"<local-path>")
from lib import *
def bareiss(M):
    M=[row[:] for row in M]; n=len(M); sign=1; prev=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]!=0: M[k],M[i]=M[i],M[k]; sign=-sign; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n):
                M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return sign*M[n-1][n-1]
def orbit_vecs(T,v,n):
    o=[sp.Matrix(v)]
    for _ in range(n-1): o.append(T*o[-1])
    return [list(map(int,r)) for r in o]
def vp_seq(Cm,T,theta,h,kmax):
    r=len(Cm); orb=orbit_vecs(T,theta,h)
    N=[[0]*r for _ in range(r)]
    out={}
    for k in range(1,kmax+1):
        v=orb[(k-1)%h]
        for a in range(r):
            for b in range(r): N[a][b]+=v[a]*v[b]
        if k>=r and sp.Matrix(N).rank()==r:
            CN=[[sum(Cm[a][c]*N[c][b] for c in range(r)) for b in range(r)] for a in range(r)]
            out[k]=bareiss(CN)
        else:
            Mx=sp.Matrix(Cm)*sp.Matrix(N); x=sp.symbols('x')
            cp=sp.Poly(Mx.charpoly(x).as_expr(),x).all_coeffs()[::-1]  # ascending
            nz=[(i,c) for i,c in enumerate(cp) if c!=0][0]
            out[k]=int(nz[1]*(-1)**(r-nz[0]))
    return out
if __name__=="__main__":
    C=C8; F8,G8,T8=bip(C8)
    s=vp_seq(C,T8,TH,30,60)
    print([s[k] for k in range(1,31)])
    import json; json.dump(s,open('<local-path>','w'))
