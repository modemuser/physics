from lib import *
from partAB import pocket, split
import json, math
OUT={}
R8=e8.ROOTS
x=sp.symbols('x')
# --- E9: e(Tp)=w e(p)
C,Fm,Gm,T,K=pocket(9,5)
Wm=sp.zeros(8,8)
for j in range(8):
    ej=sp.Matrix([1 if i==j else 0 for i in range(9)]); e,a,Tt=split(list(T*ej),9)
    for i in range(8): Wm[i,j]=e[i]
# T delta
dl=sp.Matrix(list(THETA)+[1]); print("T delta == delta:",T*dl==dl)
okw=True
for k in K:
    kv=sp.Matrix(k); e0,a0,_=split(k,9); e1,a1,_=split(list(T*kv),9)
    if sp.Matrix(e1)!=Wm*sp.Matrix(e0): okw=False
print("e(Tp)=w e(p) on pocket:",okw)
OUT['E9_e_Tp_equals_w_e_p']=okw
# w order and w^6 order
Wp=sp.eye(8)
for k in range(1,31):
    Wp=Wp*Wm
    if Wp==sp.eye(8): print("order of w =",k); OUT['E9_order_w']=k; break
# w-phase on e(V): order 5
# --- E13: family P on E8 part and zero roots
C,Fm,Gm,T,K=pocket(13,8)
P8=(refl(cartan(8),7)*refl(cartan(8),8))**2
zs=[(0,0,0,0,0,1,0,0),(0,0,0,0,1,1,1,0),(0,0,0,1,1,1,1,1)]
imgs=[tuple(int(t) for t in P8*sp.Matrix(z)) for z in zs]
print("P on zero roots:",imgs)
OUT['E13_P_on_zero_roots']=imgs
# are zero roots related by W(E8) elements? inner products
Z=sp.Matrix(zs)
print("Gram of zero roots:",(Z*E8G*Z.T).tolist())
# E8 part of V rank4: P-invariant?
Bm=sp.Matrix(K).T
Es=sp.Matrix.hstack(*[sp.Matrix(split(k,13)[0]) for k in K])
PE=P8*Es
print("dim eV cap P eV:",8-sp.Matrix.hstack(Es,PE).rank()+ (0))
rk=sp.Matrix.hstack(Es,PE).rank(); print("rank [eV|P eV]",rk)
OUT['E13_dim_eV_cap_PeV']=8-rk
# does P8 permute the zero roots up to sign as a set? orbit
# orth complement of e(V) in E8: contains z1,z2,z3 and one more
ns=(Es.T*E8G).nullspace()
print("complement of e(V) in E8 rank:",len(ns))
# fourth vector orth to zero roots in complement
Zs=sp.Matrix(zs).T
comp=sp.Matrix.hstack(*ns)
# find vector in complement orthogonal to z's
M=(Zs.T*E8G*comp)
nn=M.nullspace()
v4=comp*nn[0]; v4=v4*sp.ilcm(*[sp.fraction(t)[1] for t in v4])
print("4th complement vector:",v4.T.tolist(),"norm",(v4.T*E8G*v4)[0,0])
OUT['E13_complement_4th']=v4.T.tolist()[0]; OUT['E13_complement_4th_norm']=int((v4.T*E8G*v4)[0,0])
# pairings of 4th with theta and omega_6
print("4th . theta",(v4.T*E8G*sp.Matrix(THETA))[0,0],"node6 coeff", v4[5])
# --- S invariance
q=5; J=sp.ones(q,q); S=sp.Rational(2,q)*J-sp.eye(q)
l=sp.Matrix([-1,-1,1,1,1])
Gm_=sp.eye(q)-J
# W_V = {a: a^T Gm l = 0}
Wv=(l.T*Gm_).nullspace()
Wm_=sp.Matrix.hstack(*Wv)
SW=S*Wm_
print("dim W_V cap S W_V:",4-(sp.Matrix.hstack(Wm_,SW).rank()-4))
OUT['E13_dim_WV_cap_SWV']=4-(sp.Matrix.hstack(Wm_,SW).rank()-4)
print("S l =",(S*l).T.tolist())
# is the time vector w=(1,1,1,1,1) in W_V ? (w^T Gm l)
w=sp.Matrix([1]*5); print("w^T (1-J) l =",(w.T*Gm_*l)[0,0], " (w in W_V iff 0)")
# E21 zero nodes
C,Fm,Gm,T,K=pocket(21,8)
zn=[i+1 for i in range(21) if all(k[i]==0 for k in K)]
print("E21 zero nodes:",zn); OUT['E21_zero_nodes']=zn
for N,h in [(9,5),(13,8)]:
    C,Fm,Gm,T,K=pocket(N,h)
    print(N,"zero nodes",[i+1 for i in range(N) if all(k[i]==0 for k in K)])
json.dump(OUT,open('partH.json','w'),default=str)
