import sympy as sp, numpy as np
from tick import *
# (a) exact series of omega, theta along direction n
K,a,b,c=sp.symbols('K a b c',positive=True)
# n=(a,b,c) unit; k=K n
x=[K*a,K*b,K*c]
Q=a**2*b**2+a**2*c**2+b**2*c**2
Pi=sp.cos(x[0])*sp.cos(x[1])*sp.cos(x[2]); C=sp.cos(x[0]/2)*sp.cos(x[1]/2)*sp.cos(x[2]/2)
# solve cos(2 th)=Pi, cos(om)=C as series th=K/2(1+t2 K^2): match
t2,w2=sp.symbols('t2 w2')
th=K/2*(1+t2*K**2); om=K/2*(1+w2*K**2)
eq1=sp.series(sp.cos(2*th)-Pi,K,0,6).removeO(); eq2=sp.series(sp.cos(om)-C,K,0,6).removeO()
e1=sp.expand(eq1.subs(c,sp.sqrt(1-a**2-b**2))); e2=sp.expand(eq2.subs(c,sp.sqrt(1-a**2-b**2)))
Qs=Q.subs(c,sp.sqrt(1-a**2-b**2))
print("orders K^0,K^2 vanish:",sp.simplify(e1.coeff(K,2)),sp.simplify(e2.coeff(K,2)))
t2s=sp.solve(e1.coeff(K,4),t2)[0]; w2s=sp.solve(e2.coeff(K,4),w2)[0]
print("theta: t2 - (-Q/6) =",sp.simplify(t2s+Qs/6)," omega: w2 - (-Q/24) =",sp.simplify(w2s+Qs/24))
# (b) K_x = exp(pi S_x)? and K_x R_x K_x^-1
from scipy.linalg import expm
Rp=[R[2],R[0],R[1]]
Sd=[D2((L[a_]-Rp[a_])/2) for a_ in range(3)]
for j,(nm,Kk) in enumerate([("K_x",K_[1] if False else None)]): pass
from tick import K as Kl
for nm,Kk,ax in [("half turn about x (flips y,z)",Kl[1],0),("about y",Kl[2],1),("about z",Kl[0],2)]:
    print(nm,"= expm(pi S_a)?",np.abs(Kk-expm(np.pi*Sd[ax])).max(),"; = expm(-pi S_a)?",np.abs(Kk-expm(-np.pi*Sd[ax])).max())
print("K_x conj of R_b:",[ (np.abs(Kl[1]@D2(R[b])@Kl[1].T-D2(R[b])).max().round(3),np.abs(Kl[1]@D2(R[b])@Kl[1].T+D2(R[b])).max().round(3)) for b in range(3)],"(commutes?, anticommutes?)")
print("K_x conj of L_b:",[ (np.abs(Kl[1]@D2(L[b])@Kl[1].T-D2(L[b])).max().round(3),np.abs(Kl[1]@D2(L[b])@Kl[1].T+D2(L[b])).max().round(3)) for b in range(3)])
