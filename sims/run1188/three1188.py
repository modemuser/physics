import sympy as sp, itertools
x,y,z=sp.symbols('x y z', real=True); X=sp.Matrix([x,y,z]); V=[x,y,z]
a=sp.symbols('a1:4', real=True); b=sp.symbols('b1:4', real=True)
Pa=sp.Matrix(a); Pb=sp.Matrix(b)
ra=sp.sqrt(((X-Pa).T*(X-Pa))[0]); rb=sp.sqrt(((X-Pb).T*(X-Pb))[0]); dab=sp.sqrt(((Pa-Pb).T*(Pa-Pb))[0])
lnS=sp.log(ra+rb+dab)
crossT=sp.Matrix(3,3,lambda i,j: sp.diff(lnS,a[i],b[j])+sp.diff(lnS,a[j],b[i]))   # generic pair, unit strength
places=[sp.Matrix([0,0,2]),sp.Matrix([sp.Rational(1,3),0,-3]),sp.Matrix([sp.Rational(5,2),sp.Rational(-3,2),sp.Rational(1,2)])]
Ap=[sp.Rational(1,3),sp.Rational(1,5),sp.Rational(1,4)]; Bm=[sp.Rational(1,7),sp.Rational(2,5),sp.Rational(1,9)]
r=[sp.sqrt(((X-P).T*(X-P))[0]) for P in places]
u=sum(Ap[k]/r[k] for k in range(3)); v=sum(Bm[k]/r[k] for k in range(3))
chi=sp.zeros(3,3)
for k in range(3):
    n=(X-places[k])/r[k]
    chi+=sp.Matrix(3,3,lambda i,j: Ap[k]*Bm[k]*((1 if i==j else 0)-n[i]*n[j])/(2*r[k]**2))
F=[sp.zeros(3,1) for _ in range(3)]
for A,B in itertools.combinations(range(3),2):
    c=Ap[A]*Bm[B]+Ap[B]*Bm[A]
    sub={**{a[i]:places[A][i] for i in range(3)},**{b[i]:places[B][i] for i in range(3)}}
    chi+=c*crossT.subs(sub)
    dv=places[A]-places[B]; d=sp.sqrt((dv.T*dv)[0]); n=dv/d
    F[A]+=-2*c*n/d**2; F[B]+=2*c*n/d**2                      # Newton's less Coulomb's, on A towards B
R=[sum(F[k][i]/r[k] for k in range(3)) for i in range(3)]
lap=lambda f: sum(sp.diff(f,w,2) for w in V)
tr=chi[0,0]+chi[1,1]+chi[2,2]
h=sp.Matrix(3,3,lambda i,j: (2*u*v if i==j else 0)-8*chi[i,j]); trh=h[0,0]+h[1,1]+h[2,2]
def bracket(i,j): return sum(sp.diff(h[j,k],V[k],V[i])+sp.diff(h[i,k],V[k],V[j]) for k in range(3))-lap(h[i,j])-sp.diff(trh,V[i],V[j])
dot=sum(sp.diff(u,w)*sp.diff(v,w) for w in V)
def C(i,j): return u*sp.diff(v,V[i],V[j])+v*sp.diff(u,V[i],V[j])-3*(sp.diff(u,V[i])*sp.diff(v,V[j])+sp.diff(u,V[j])*sp.diff(v,V[i]))+(2*dot if i==j else 0)
print("net forces add to nothing:", [sp.nsimplify(sum(F[k][i] for k in range(3))) for i in range(3)])
for pt in ({x:sp.Rational(7,5),y:sp.Rational(-9,4),z:sp.Rational(3,7)},{x:sp.Rational(-11,3),y:sp.Rational(2,7),z:sp.Rational(13,5)}):
    ev=lambda e: float(sp.N(e.subs(pt),25))
    src=max(abs(ev(lap(chi[i,j])-(sp.diff(u,V[i])*sp.diff(v,V[j])+sp.diff(u,V[j])*sp.diff(v,V[i])))) for i in range(3) for j in range(3))
    mis=[ev(2*sum(sp.diff(chi[i,j],V[j]) for j in range(3))-sp.diff(tr,V[i])-R[i]) for i in range(3)]
    size=max(abs(ev(R[i])) for i in range(3))
    held=max(abs(ev(bracket(i,j)/2+C(i,j))) for i in range(3) for j in range(3))
    letgo=max(abs(ev(bracket(i,j)/2+C(i,j)+2*(sp.diff(R[j],V[i])+sp.diff(R[i],V[j])))) for i in range(3) for j in range(3))
    print("point",[str(pt[w]) for w in V],": source %.1e ; mismatch - sum F/r %.1e (size of R %.1e) ; held %.2e ; let go %.1e"%(src,max(abs(m) for m in mis),size,held,letgo))
