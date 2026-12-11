import sys, os
sys.path.insert(0,"<local-path>")
os.chdir("<local-path>")
from common import *
from sympy import Rational as R, Matrix
Cm=Cm8
cop={c:[Matrix(r) for r in MATTER if ci(r)==c] for c in range(4)}
t={c+1:sum(cop[c],sp.zeros(8,1))/16 for c in range(4)}
for a in t: print("t",a,list(t[a]))
ip=lambda x,y:(x.T*Cm*y)[0,0]
th=Matrix(list(e8.THETA)); print("theta",list(th), ip(th,th))
# P as in Lean: mirror7 * mirror 6 (idx) squared
def mirror(i):
    M=sp.eye(8)
    for b in range(8): M[i,b]-=Cm[i,b]
    return M
A=mirror(6)*mirror(5); P=A*A   # idx6=node7, idx7=node8 -> Lean: mirror 7 * mirror 6?
A=mirror(7)*mirror(6); P=A*A
print(P)
N=th+P*th+P*P*th; print("N",list(N), ip(th,P*th), ip(th,P*P*th), ip(N,N), ip(th,N))
c3=3*th-N; print("3c",list(c3), ip(c3,c3), ip(N,c3))
d=[3*th-N,3*P*th-N,3*P*P*th-N]; print([ip(x,x) for x in d], list(sum(d,sp.zeros(8,1))))
c=c3/3
u=[sp.zeros(8,1),3*c,3*(c+P*c)]; s=sum(u,sp.zeros(8,1))
dd=[3*x-s for x in u]; print("across tri",[ip(x,x) for x in dd])
orb=[th]
for k in range(1,30): orb.append(T8*orb[-1]) if False else None
print("---- day")
Cc=T8 if 'T8' in dir() else None
F,G,T8=bip(cartan_N(8)); T8=Matrix(T8)
orb=[th]
for k in range(1,30): orb.append(T8*orb[-1])
assert T8**30==sp.eye(8)
print("rho1",list(orb[1]),"rho29",list(orb[29]))
print("P r1==r0",P*orb[1]==orb[0],"P r0==r29",P*orb[0]==orb[29],"P r29==r1",P*orb[29]==orb[1])
print("r1-r0",list(orb[1]-orb[0]),"r0-r29",list(orb[0]-orb[29]),"r29-r1",list(orb[29]-orb[1]))
T4={a:4*t[a] for a in t}
for a in T4: print(a,list(T4[a]),[ip(T4[a],orb[k]) for k in (29,0,1)])
print([ip(orb[29],orb[0]),ip(orb[0],orb[1]),ip(orb[29],orb[1])])
