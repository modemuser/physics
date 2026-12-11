import sympy as sp, mpmath as mp
from calc import *
from num import *
U,G,g=build(M1,M2,d)
# polynomial identity: N psi^2 G_ij = 1/2[U(U_ij - delta Lap U) - 3U_iU_j + delta|grad U|^2]
X=[x,y,z]
H=lambda i,j: sp.diff(U,X[i],X[j])
for i,j in [(0,0),(2,2),(0,2),(1,2)]:
    N_=(1-U/2)/(1+U/2); psi_=1+U/2
    lhs=N_*psi_**2*G(i,j)
    rhs=sp.Rational(1,2)*(U*(H(i,j)-(1 if i==j else 0)*sum(H(k,k) for k in range(3)))-3*sp.diff(U,X[i])*sp.diff(U,X[j])+(1 if i==j else 0)*sum(sp.diff(U,v)**2 for v in X))
    print(i,j,'poly identity residual at random point:',sp.N((lhs-rhs).subs({x:0.7,y:-0.3,z:0.4,M1:1.3,M2:0.8,d:4}),15))
# divergence of J_iz (with Laplace U dropped: use full expression of rhs) numerically at a random point
J=lambda i,j: sp.Rational(1,2)*(U*(H(i,j)-(1 if i==j else 0)*sum(H(k,k) for k in range(3)))-3*sp.diff(U,X[i])*sp.diff(U,X[j])+(1 if i==j else 0)*sum(sp.diff(U,v)**2 for v in X))
for j in range(3):
    div=sum(sp.diff(J(i,j),X[i]) for i in range(3))
    print('div J_.%d ='%j, sp.N(div.subs({x:0.7,y:-0.3,z:0.4,M1:1.3,M2:0.8,d:4}),12))
print('trace J =',sp.N(sum(J(i,i) for i in range(3)).subs({x:0.7,y:-0.3,z:0.4,M1:1.3,M2:0.8,d:4}),12))
mp.mp.dps=25
m1,m2,dd=2,3,7
print('exact test M1=2,M2=3,d=7 (M1+M2<d): Newton',mp.mpf(m1*m2)/dd**2)
for cz in [mp.mpf(1)/2,mp.mpf(7)/2,mp.mpf(6)]:
    print(' plane c=',cz,mp.nstr(plane('Npsi2',cz,m1,m2,dd),20))
print(' sphere R=1.5',mp.nstr(sphere('Npsi2',1.5,m1,m2,dd),20))
print(' sphere R=3',mp.nstr(sphere('Npsi2',3,m1,m2,dd),20))
for nm in ['flat','psi4','Npsi4']:
    print(nm,'plane c=3.5',mp.nstr(plane(nm,mp.mpf(7)/2,m1,m2,dd),12),' c=1',mp.nstr(plane(nm,1,m1,m2,dd),12),'ratio to Newton',mp.nstr(plane(nm,mp.mpf(7)/2,m1,m2,dd)/(mp.mpf(6)/49),10))
