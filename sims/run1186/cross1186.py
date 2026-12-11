import sympy as sp
p,q=sp.symbols('p q')                       # u+ and u- at the place
P=sp.symbols('p1:4'); Q=sp.symbols('q1:4')  # their slopes
p11,p22,p12,p13,p23,q11,q22,q12,q13,q23=sp.symbols('p11 p22 p12 p13 p23 q11 q22 q12 q13 q23')
PH=sp.Matrix([[p11,p12,p13],[p12,p22,p23],[p13,p23,-p11-p22]])   # harmonic: no trace
QH=sp.Matrix([[q11,q12,q13],[q12,q22,q23],[q13,q23,-q11-q22]])
def d1(F,i): return sp.diff(F,p)*P[i]+sp.diff(F,q)*Q[i]
def d2(F,i,j): return (sp.diff(F,p,2)*P[i]*P[j]+sp.diff(F,p,q)*(P[i]*Q[j]+P[j]*Q[i])+sp.diff(F,q,2)*Q[i]*Q[j]
                       +sp.diff(F,p)*PH[i,j]+sp.diff(F,q)*QH[i,j])
chi=1+p; psi=1+q; L=chi*psi; N=(1-p*q)/L
lap=lambda F: sum(d2(F,i,i) for i in range(3)); dot=lambda F,G: sum(d1(F,i)*d1(G,i) for i in range(3))
E=[(psi*P[i]-chi*Q[i])/L**2 for i in range(3)]; E2=sum(e**2 for e in E)
R00=N*(lap(N)+dot(L,N)/L)/L**2
def Rij(i,j): return (-d2(L,i,j)/L+2*d1(L,i)*d1(L,j)/L**2-(d2(N,i,j)-(d1(N,i)*d1(L,j)+d1(N,j)*d1(L,i))/L)/N
                      -((lap(L)/L+dot(L,N)/(L*N)) if i==j else 0))
l00=sp.factor(sp.simplify(R00/N**2-E2))
print("time-time leftover (local frame):", l00)
PQ=sum(P[i]*Q[i] for i in range(3))
def B(i,j): return p*QH[i,j]+q*PH[i,j]-3*(P[i]*Q[j]+P[j]*Q[i])+(2*PQ if i==j else 0)
ok=True
for i in range(3):
    for j in range(i,3):
        lij=sp.simplify(Rij(i,j)-L**2*((E2 if i==j else 0)-2*E[i]*E[j]))     # coordinate components
        rem=sp.factor(sp.simplify(lij-B(i,j)/(1-p*q)))
        print("space-space",i+1,j+1,": leftover - cross/(1-pq) =",rem)
