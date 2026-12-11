import json, sympy as sp, numpy as np
from sympy import cyclotomic_poly, symbols, Poly, ZZ
x=symbols('x')
def edges(n):
    # tower order: 1-3, 3-4, 4-2, 4-5, 5-6, ...
    E=[(1,3),(3,4),(4,2)]+[(k,k+1) for k in range(4,n)]
    return [(a,b) for a,b in E if a<=n and b<=n]
def coxpoly(n):
    A=np.zeros((n,n),dtype=object)
    for i in range(n):
        for j in range(n): A[i][j]=0
    C=sp.zeros(n,n)
    for i in range(n): C[i,i]=2
    for a,b in edges(n): C[a-1,b-1]=-1; C[b-1,a-1]=-1
    # reflection s_i on root coords: v -> v - (alpha_i^vee, v) alpha_i ; (alpha_i^vee, alpha_j)=C[i,j]
    c=sp.eye(n)
    for i in range(n):  # c = s_n ... s_1 : apply s_1 first
        S=sp.eye(n)
        for j in range(n): S[i,j]-=C[i,j]
        c=S*c
    return Poly(c.charpoly(x).as_expr(),x,domain=ZZ)
def rootcount(n):
    return None
cyc={m:Poly(cyclotomic_poly(m,x),x,domain=ZZ) for m in range(1,121)}
out={}
for n in range(3,41):
    p=coxpoly(n); mult={}
    for m in range(1,121):
        while True:
            q,r=sp.div(p,cyc[m])
            if r.is_zero: p=q; mult[m]=mult.get(m,0)+1
            else: break
    rem=p
    roots=np.roots([float(c) for c in rem.all_coeffs()]) if rem.degree()>0 else []
    stretch=max([abs(z) for z in roots if abs(z.imag)<1e-9 and abs(z)>1+1e-9],default=1.0)
    out[n]=dict(cyc=mult,rem=str(rem.as_expr()),remdeg=rem.degree(),stretch=float(stretch))
    print(n,mult,'rem deg',rem.degree(),'stretch %.9f'%stretch)
# residue pattern
H=[2,3,5,8,12,18,30]
print('residues of n (3..40) where Phi_m divides:')
res={}
for m in H+[13,21,34,4,6,7,9,10]:
    ns=[n for n in out if m in out[n]['cyc']]
    res[m]=ns; print(m,ns)
# combos
def least(ms):
    return [n for n in out if all(m in out[n]['cyc'] for m in ms)]
print('combos within 3..40:',{str(ms):least(ms)[:3] for ms in [[2,3,5],[2,3],[3,5],[2,5],[5,8],[2,3,5,8]]})
# extended: use residues pattern prediction beyond 40 (period lcm) - test by direct computation to 80 for Phi_m presence only
ext={}
for n in range(41,101):
    p=coxpoly(n); f=[m for m in H+[13,21,34] if sp.div(p,cyc[m])[1].is_zero] if False else None
# Coxeter number from roots count: E_n n=3..8 roots 8? (A2xA1: 8) ; h=roots/rank only for irreducible
print('h=roots/rank:',{n:(r,n) for n,r in {4:20,5:40,6:72,7:126,8:240}.items()})
# link block eigenvalue k-bonacci
for L in range(1,9):
    r=np.roots([1]+[-1]*L); print('links',L,'n',8+L,'max',max(abs(r)))
json.dump(dict(table={str(k):v for k,v in out.items()},residues={str(k):v for k,v in res.items()}),open('results.json','w'),indent=1)
