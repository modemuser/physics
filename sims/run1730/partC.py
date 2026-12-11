import sys; sys.path.insert(0,"<local-path>")
from lib import *
import math
from sympy import mobius, totient, divisors, gcd
x=sp.symbols('x')
def ram(d,q):
    g=math.gcd(d,q); qq=q//g
    return int(mobius(qq)*totient(q)/totient(qq))
print("== C1: Ramanujan sum structure c_30(d) = sum_{e | gcd(d,30)} mu(30/e) e, so T_r = 30 I - 10 P_10 - 6 P_6 + 5 P_5 + 3 P_3 + 2 P_2 - P_1 (P_e = [e | i-j]); coefficient table")
print({e:int(mobius(30//e))*e for e in divisors(30)})
for r in (5,11,13):
    T=Matrix(r,r,lambda i,j:ram(abs(i-j),30))
    S=30*sp.eye(r)
    for e in divisors(30):
        if e==30: continue
        S+= int(mobius(30//e))*e*Matrix(r,r,lambda i,j:1 if (i-j)%e==0 else 0) if e!=15 else sp.zeros(r,r)
    # e=30 term is 30*[30|i-j] = 30 I within |i-j|<15 ; e=15 term needs |i-j|=15 absent
    print(f" r={r}: T_r == sum over divisors: {T==S}")
print("== C2: eigenvectors of T_r (exact) for the rational mu, r=11, 5, 13")
for r in (5,11,13):
    T=Matrix(r,r,lambda i,j:ram(abs(i-j),30))
    for mu in sorted(set(T.eigenvals())):
        ns=(T-mu*sp.eye(r)).nullspace()
        if mu!=0 or True:
            print(f" r={r} mu={mu} mult={len(ns)} vectors:",[list(v) for v in ns][:4])
print("== C3: discriminants / fields of the irreducible factors (r=6..9)")
for r in (6,7,8,9):
    T=Matrix(r,r,lambda i,j:ram(abs(i-j),30))
    cp=T.charpoly(x).as_expr()
    for f,m in sp.factor_list(cp)[1]:
        P=Poly(f,x)
        if P.degree()>1:
            D=sp.discriminant(f,x)
            print(f" r={r} factor {f}: degree {P.degree()}, disc {D} = {sp.factorint(D)}, Galois-type: {'square disc (cyclic)' if sp.sqrt(D).is_integer else 'non-square'}")
print("== C4: sub-orbits of stride s: lines used, rank, pencil spectrum lambda (A^-1 B_I), weight = multiplicity of each line")
import numpy as np
T30,orb,h=day(C8,TH8)
Lf=orb[:15]; A=G(Lf,8); Ai=A.inv(); Cm=Matrix(C8)
for s in (1,2,3,5,6,10,15):
    idx=[(s*j)%30 for j in range(30//s)]
    vecs=[orb[i] for i in idx]
    Gs=G(vecs,8); rk=Gs.rank()
    # pdet(C Gs)
    cp=Poly((Cm*Gs).charpoly(x).as_expr(),x).all_coeffs()[::-1]
    pd=[a for a in cp if a!=0][0]*(-1)**(8-[i for i,a in enumerate(cp) if a!=0][0])
    lineset=sorted({(i%15) for i in idx})
    lam=(Ai*Gs).charpoly(x)
    print(f" stride {s:2d}: {len(vecs)} vectors on {len(lineset)} lines {lineset}, rank {rk}, pdet(C G)={pd} (45^2=2025,20^2=400,6^2=36,5^2=25,3^2=9,2^2=4 expected from 1716), eig(A^-1 G) factor {sp.factor(lam.as_expr())}")
