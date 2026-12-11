import sympy as sp
x,y,z=sp.symbols('x y z', real=True); X=(x,y,z)
r1=sp.sqrt(x**2+y**2+(z-2)**2); r2=sp.sqrt(x**2+y**2+(z+3)**2)
def check(a1,a2,b1,b2,label):
    up=a1/r1+a2/r2; um=b1/r1+b2/r2; chi=1+up; psi=1+um
    L=chi*psi; N=(1-up*um)/L; Phi=1/psi-1/chi
    g=lambda f:[sp.diff(f,v) for v in X]; lap=lambda f:sum(sp.diff(f,v,2) for v in X)
    dot=lambda A,B:sum(p*q for p,q in zip(A,B))
    dN,dL,dP=g(N),g(L),g(Phi)
    EBL=[(psi*c-chi*p)/L**2 for c,p in zip(g(chi),g(psi))]      # field in a local frame, from the two tables
    EPhi=[d/(N*L) for d in dP]                                   # field in a local frame, from the potential
    R00=N*(lap(N)+dot(dL,dN)/L)/L**2
    Rij=lambda i,j: -sp.diff(L,X[i],X[j])/L+2*dL[i]*dL[j]/L**2-(sp.diff(N,X[i],X[j])-(dN[i]*dL[j]+dN[j]*dL[i])/L)/N-(lap(L)/L+dot(dL,dN)/(L*N) if i==j else 0)
    pt={x:sp.Rational(7,5),y:sp.Rational(-9,4),z:sp.Rational(3,7)}
    ev=lambda e: float(sp.N(e.subs(pt),30))
    R3=sum(Rij(i,i)+ (sp.diff(N,X[i],2)-2*dN[i]*dL[i]/L)/N + dot(dL,dN)/(L*N) for i in range(3))/L**2  # not used
    # space's own curvature (3-metric L^2 delta): R3 = -4 lap L / L^3 + 2 |dL|^2 / L^4
    R3=-4*lap(L)/L**3+2*dot(dL,dL)/L**4
    print(label)
    print("  P1 energy equation: 3R - 2E^2 =", ev(R3-2*dot(EBL,EBL)), "  (3R =",ev(R3),")")
    print("  P2 Gauss for the tables' field:", ev(sum(sp.diff(L**3*EBL[i]/L,X[i]) for i in range(3))))
    print("  P4 field from potential minus tables' field:", [ev(EPhi[i]-EBL[i]) for i in range(3)], " Gauss for the potential:", ev(sum(sp.diff(L/N*dP[i],X[i]) for i in range(3))))
    for nm,E in (("tables' field",EBL),("potential's field",EPhi)):
        E2=dot(E,E)
        l00=ev(R00/N**2-E2)                                   # in a local frame
        lij=[[ev(Rij(i,j)/L**2-((E2 if i==j else 0)-2*E[i]*E[j])) for j in range(3)] for i in range(3)]
        print("  leftover with",nm,": time-time %.3e ; trace of space-space %.3e ; size of space-space %.3e"%(l00,sum(lij[i][i] for i in range(3)),max(abs(v) for r in lij for v in r)))
check(sp.Rational(1,3),sp.Rational(1,5),sp.Rational(1,3)*sp.Rational(1,2),sp.Rational(1,5)*sp.Rational(1,2),"one shape (b = a/2): control")
check(sp.Rational(1,3),sp.Rational(1,5),0,0,"balanced, minus table flat: control")
check(sp.Rational(1,3),sp.Rational(1,5),sp.Rational(1,3),sp.Rational(1,5),"two bodies without charge")
check(sp.Rational(1,3),sp.Rational(1,5),sp.Rational(1,7),sp.Rational(2,5),"two shapes: bodies with different charge for their mass")
check(sp.Rational(1,3),0,0,sp.Rational(2,5),"two shapes: one body in each table (opposite balanced charges)")
