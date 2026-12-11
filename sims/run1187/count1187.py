import sympy as sp
x,y,z=sp.symbols('x y z', real=True); X=sp.Matrix([x,y,z])
x1=sp.symbols('a1:4', real=True); x2=sp.symbols('b1:4', real=True)      # places of the two bodies
P1=sp.Matrix(x1); P2=sp.Matrix(x2)
r1=sp.sqrt(((X-P1).T*(X-P1))[0]); r2=sp.sqrt(((X-P2).T*(X-P2))[0]); d=sp.sqrt(((P1-P2).T*(P1-P2))[0])
A1,A2,B1,B2=sp.symbols('A1 A2 B1 B2')                                   # strengths in the two tables
u=A1/r1+A2/r2; v=B1/r1+B2/r2
V=[x,y,z]
def same(r,P,c):   # one body alone: c (delta - n n)/(2 r^2)
    n=(X-P)/r
    return sp.Matrix(3,3,lambda i,j: c*((1 if i==j else 0)-n[i]*n[j])/(2*r**2))
lnS=sp.log(r1+r2+d)
cross=sp.Matrix(3,3,lambda i,j: (A1*B2+A2*B1)*(sp.diff(lnS,x1[i],x2[j])+sp.diff(lnS,x1[j],x2[i])))
chi=same(r1,P1,A1*B1)+same(r2,P2,A2*B2)+cross
pt={x:sp.Rational(7,5),y:sp.Rational(-9,4),z:sp.Rational(3,7),x1[0]:0,x1[1]:0,x1[2]:2,x2[0]:sp.Rational(1,3),x2[1]:0,x2[2]:-3,
    A1:sp.Rational(1,3),A2:sp.Rational(1,5),B1:sp.Rational(1,7),B2:sp.Rational(2,5)}
ev=lambda e: float(sp.N(e.subs(pt),25))
lap=lambda f: sum(sp.diff(f,w,2) for w in V)
print("source check  lap chi_ij - (Di u Dj v + Dj u Di v):", max(abs(ev(lap(chi[i,j])-(sp.diff(u,V[i])*sp.diff(v,V[j])+sp.diff(u,V[j])*sp.diff(v,V[i])))) for i in range(3) for j in range(3)))
tr=chi[0,0]+chi[1,1]+chi[2,2]
print("trace  tr chi - u v:", ev(tr-u*v), "  (u v =",ev(u*v),")")
dv=[sum(sp.diff(chi[i,j],V[j]) for j in range(3))-sp.diff(u*v,V[i])/2 for i in range(3)]
print("divergence  Dj chi_ij - (1/2) Di(u v):", [ev(e) for e in dv])
# what is left, if anything: compare with simple harmonic candidates
c=A1*B2+A2*B1
cand={"1/(r1 d)":c/(r1*d),"1/(r2 d)":c/(r2*d),"1/(r1 r2)":c/(r1*r2)}
for k,e in cand.items(): print("   ",k,"=",ev(e))
# second question: is twice the divergence the slope of the trace?
w=[2*sum(sp.diff(chi[i,j],V[j]) for j in range(3))-sp.diff(tr,V[i]) for i in range(3)]
print("2 Dj chi_ij - Di(tr chi):", [ev(e) for e in w])
print("tr chi - u v + c(1/(r1 d) + 1/(r2 d)):", ev(tr-u*v+c/(r1*d)+c/(r2*d)))
# the repair's bracket for h = 2 u v delta - 8 chi against minus twice the cross term
h=sp.Matrix(3,3,lambda i,j: (2*u*v if i==j else 0)-8*chi[i,j]); trh=h[0,0]+h[1,1]+h[2,2]
def bracket(i,j): return sum(sp.diff(h[j,k],V[k],V[i])+sp.diff(h[i,k],V[k],V[j]) for k in range(3))-lap(h[i,j])-sp.diff(trh,V[i],V[j])
dot=sum(sp.diff(u,w_)*sp.diff(v,w_) for w_ in V)
def C(i,j): return u*sp.diff(v,V[i],V[j])+v*sp.diff(u,V[i],V[j])-3*(sp.diff(u,V[i])*sp.diff(v,V[j])+sp.diff(u,V[j])*sp.diff(v,V[i]))+(2*dot if i==j else 0)
print("bracket(h)/2 + cross term (should vanish):", max(abs(ev(bracket(i,j)/2+C(i,j))) for i in range(3) for j in range(3)), "  size of cross term:", max(abs(ev(C(i,j))) for i in range(3) for j in range(3)))
# third question: is the mismatch the potential of the two forces, along the line joining the bodies?
nd=(P1-P2)/d
R=[-2*c*nd[i]*(1/r1-1/r2)/d**2 for i in range(3)]
print("mismatch - closed form:", [ev(w[i]-R[i]) for i in range(3)])
print("force 2c/d^2 against (m1 m2 - q1 q2)/d^2:", ev(2*c/d**2), ev(((A1+B1)*(A2+B2)-(A1-B1)*(A2-B2))/d**2))
print("bracket(h)/2 + cross + 2(Di Rj + Dj Ri) (should vanish):", max(abs(ev(bracket(i,j)/2+C(i,j)+2*(sp.diff(R[j],V[i])+sp.diff(R[i],V[j])))) for i in range(3) for j in range(3)))
