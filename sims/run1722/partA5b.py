from base import *
import cmath
def bareiss(M):
    M=[list(map(int,r)) for r in M]; n=len(M); sign=1; prev=1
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
def vpk(k):
    X=np.array([ORB[j%30] for j in range(k)])
    N=(X.T@X).astype(object)
    return bareiss((Cc.astype(object)@N))
Vp={k:vpk(k) for k in range(8,661)}
json.dump({str(k):v for k,v in Vp.items()},open("vp660.json","w"))
t=sp.symbols('t')
polys={}
allgood=True
for r in range(30):
    ks=[k for k in range(8,661) if k%30==r]
    pts=[(k//30,Vp[k]) for k in ks]
    P=sp.interpolate(pts[:9],t)
    good=all(P.subs(t,a)==b for a,b in pts[9:])
    polys[r]=P
    allgood&=good
    print(r,len(pts),"holds on",len(pts)-9,"extra:",good)
print("ALL",allgood)
# in k: P_r(k) = poly in k: substitute t=(k-r)/30
kk=sp.symbols('k')
for r in (11,20,28,0,15):
    Pk=sp.expand(polys[r].subs(t,(kk-r)/30))
    print("P_%d(k) ="%r, sp.factor(Pk))
    print("   leading coeff", sp.Poly(Pk,kk).LC(), "=", sp.Poly(Pk,kk).LC()*30**8, "/30^8")
# small windows k<8 vs polynomial extrapolation (pdet of full-rank Gram)
for k in range(1,8):
    X=np.array([ORB[j] for j in range(k)]); g=(X@Cc@X.T)
    v=sp.Matrix(g.tolist()).det()
    r=k%30
    print("k",k,"Gram det",v,"P_r(t=%s)"%((k-r)//30), polys[r].subs(t,(k-r)//30))
json.dump({str(r):str(sp.expand(polys[r].subs(t,(kk-r)/30))) for r in polys},open("polys_k.json","w"))
# A4 identity
zeta=cmath.exp(2j*cmath.pi/30)
ms=[1,7,11,13,17,19,23,29]
a=[ (ORB[0]@Cc@ORB[d]) for d in range(30)]
w=[sum(a[d]*zeta**(-m*d) for d in range(30))/30 for m in ms]   # symbol weights
print("w_m",[round(x.real,6) for x in w],"prod",np.prod(w).real, "720^2/30^8",720**2/30**8)
for k in (8,11,20,28,30,45):
    Sk=np.array([[ (k if m1==m2 else sum(zeta**(j*(m2-m1)) for j in range(k))) for m2 in ms] for m1 in ms])
    print(k,(np.prod(w)*np.linalg.det(Sk)).real,Vp[k])
