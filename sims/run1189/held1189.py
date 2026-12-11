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
lap=lambda f: sum(sp.diff(f,w,2) for w in V)
c=A1*B2+A2*B1; nd=(P1-P2)/d; k=c/d**2
Lam=sp.log((r1+r2+d)/(r1+r2-d))
H=sp.Matrix(3,3,lambda i,j: k*((1 if i==j else 0)-nd[i]*nd[j])*Lam)
print("line's potential: Laplacian", ev(lap(Lam)), "; slope along the line - (1/r2 - 1/r1):", ev(sum(nd[i]*sp.diff(Lam,V[i]) for i in range(3))-(1/r2-1/r1)))
def closes(ch):
    h=sp.Matrix(3,3,lambda i,j: (2*u*v if i==j else 0)-8*ch[i,j]); trh=h[0,0]+h[1,1]+h[2,2]
    br=lambda i,j: sum(sp.diff(h[j,m],V[m],V[i])+sp.diff(h[i,m],V[m],V[j]) for m in range(3))-lap(h[i,j])-sp.diff(trh,V[i],V[j])
    dot=sum(sp.diff(u,w)*sp.diff(v,w) for w in V)
    C=lambda i,j: u*sp.diff(v,V[i],V[j])+v*sp.diff(u,V[i],V[j])-3*(sp.diff(u,V[i])*sp.diff(v,V[j])+sp.diff(u,V[j])*sp.diff(v,V[i]))+(2*dot if i==j else 0)
    return max(abs(ev(br(i,j)/2+C(i,j))) for i in range(3) for j in range(3))
print("bracket/2 + cross term, count alone (held, no line):", closes(chi))
print("bracket/2 + cross term, count plus the line's piece:", closes(chi+H))
