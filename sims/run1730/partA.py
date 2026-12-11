# A: pencil formula check for E8, classes factored, staircase formula to k=660
import sys; sys.path.insert(0,"<local-path>")
from lib import *
import json
C=Matrix(C8)
T,orb,h=day(C8,TH8)
assert h==30 and all(orb[j+15]==-orb[j] for j in range(15))
L=orb[:15]
A=G(L,8)
print("Vp_15 = det(C A) =",(C*A).det())
Ai=A.inv()
# Pi_ij = rho_i^T A^-1 rho_j
Pi=Matrix(15,15,lambda i,j:(L[i].T*Ai*L[j])[0])
# Ramanujan sums
import math
def ram(d,q=30):
    return sum(sp.cos(2*sp.pi*m*d/q) for m in range(1,q) if math.gcd(m,q)==1)
def ram_int(d):
    from sympy import mobius, totient, divisors
    g=math.gcd(d,30); q=30//g
    return int(mobius(q)*totient(30)/totient(q))
Tm=Matrix(15,15,lambda i,j:ram_int(abs(i-j)))
print("Pi == c30(i-j)/15 ? (exact)", Pi==Tm/15)
print("leverage diag", set(Pi[i,i] for i in range(15)))
# class polynomials from pencil
n=sp.symbols('n'); k=sp.symbols('k')
vp=json.load(open("<local-path>"))
vp={int(a):b for a,b in vp.items()}
res={}
for r in range(15):
    Pr=Pi[:r,:r] if r>0 else Matrix(0,0,[])
    # prod_i (n+lambda_i)= sum_j E_j n^{8-j}, E_j = sum of j-principal minors = coefficient of charpoly
    if r==0:
        poly=n**8
    else:
        z=sp.symbols('z')
        cp=Pr.charpoly(z).all_coeffs()  # z^r - E1 z^{r-1} + E2 ...
        E=[(-1)**j*cp[j] for j in range(r+1)]
        poly=sum(E[j]*n**(8-j) for j in range(0,min(r,8)+1))
        # check E_j=0 for j>8
        assert all(E[j]==0 for j in range(9,r+1)), (r,E)
    P=sp.expand(2025*poly)
    res[r]=P
    ok=all(P.subs(n,(kk-r)//15)==vp[kk] for kk in range(8,661) if kk%15==r)
    # factor
    print(f"r={r:2d} formula matches vp(k) for k=8..660 on class: {ok}   factor over Q in n: {sp.factor(P)}")
json.dump({r:str(P) for r,P in res.items()},open("<local-path>","w"))
# staircase check on all k
bad=[kk for kk in range(8,661) if res[kk%15].subs(n,kk//15)!=vp[kk]]
print("staircase formula Vp_k=2025 prod(floor(k/15)+lambda_i(k mod 15)) fails at k:",bad)
