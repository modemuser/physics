from lib import *
from partAB import pocket, split
from collections import Counter
import json, math
SM = standard_model.build(); COPY=SM["COPY"]; LAB=standard_model.LAB
R8=e8.ROOTS
OUT={}
x=sp.symbols('x')
# ---------- E9 specifics
N,h=9,5
C,Fm,Gm,T,K=pocket(N,h)
Bm=sp.Matrix(K).T; G=Bm.T*C*Bm
# A4* scaled by 5
A4=sp.Matrix([[2,-1,0,0],[-1,2,-1,0],[0,-1,2,-1],[0,0,-1,2]])
G5=5*A4.inv()
print("A4*(5) Gram",G5, "det",G5.det())
sv5=short_vectors(G5*sp.Integer(1),30); 
sv9=short_vectors(G,30)
th5={int(k):len(v) for k,v in sv5.items()}; th9={int(k):len(v) for k,v in sv9.items()}
print("theta A4*(5)",th5); print("theta V9    ",th9, "equal:",th5==th9)
OUT['E9_theta_equal_A4dual5']=(th5==th9); OUT['E9_theta']=th9
# zero roots
Gi=G.inv()
zs=[]
for r in R8:
    v=sp.Matrix(list(r)+[0]); p=Bm.T*C*v
    if all(t==0 for t in p): zs.append(r)
Z=sp.Matrix(zs).T
print("zero roots",len(zs),"rank",Z.rank())
# b of CRY-552
b=sp.Matrix([-1,0,0,-3,0,-2,0,-1]) # E8 simple root coords (sign immaterial)  [(1,0,0,3,0,2,0,1)]
b=sp.Matrix([1,0,0,3,0,2,0,1])
print("b.b",(b.T*E8G*b)[0,0])
bz=[ (b.T*E8G*sp.Matrix(r))[0,0] for r in zs]
print("b.zero roots",Counter(bz))
# e(V) . b
eb=[]
for k in K:
    e,a,Tt=split(k,9); eb.append((b.T*E8G*sp.Matrix(e))[0,0])
print("b . e(V basis):",eb)
OUT['E9_b_dot_pocket']=[int(t) for t in eb]; OUT['E9_b_dot_zeroroots']=dict(Counter(int(t) for t in bz))
# roots orthogonal to b: count
rb=[r for r in R8 if (b.T*E8G*sp.Matrix(r))[0,0]==0]
print("roots orth to b:",len(rb))
# does the A4 of zero roots lie in b-perp?  yes if all zero. is zero A4 contained in the 28 roots?
rb28=set(rb)
print("zero roots subset of b-perp roots:", all(r in rb28 for r in zs))
OUT['E9_zero_roots_in_bperp']=all(r in rb28 for r in zs); OUT['E9_n_roots_bperp']=len(rb)
# T_9 on E9: linear part action on E8 and the order of the day
# T^k on pocket: order
# T_9 acting on E8 roots: the 'w' (E8 part of Tr) order
def Eimage(v): 
    e,a,Tt=split(v,9); return e,a[0]
# w: x -> e(T x) for x in E8 (a=0).  is it linear on E8? yes since T(E8) subset E9 and e linear
Wm=sp.zeros(8,8)
for j in range(8):
    ej=sp.Matrix([1 if i==j else 0 for i in range(9)])
    e,a,Tt=split(list(T*ej),9)
    for i in range(8): Wm[i,j]=e[i]
print("w charpoly:",sp.factor(Wm.charpoly(x).as_expr()))
OUT['E9_w_charpoly']=str(sp.factor(Wm.charpoly(x).as_expr()))
# does e(V) get mapped by w equal to T on V (i.e., e(Tp)=w e(p))? 
ok=True
for k in K:
    kv=sp.Matrix(k); e0,a0,_=split(k,9); e1,a1,_=split(list(T*kv),9)
    if sp.Matrix(e1)!=Wm*sp.Matrix(e0)+ (a0[0])*sp.Matrix(split(list(T*sp.Matrix([ (1 if i==8 else 0) for i in range(9)])),9)[0]): ok=False
print("e(Tp) = w e(p) + T(p) e(T delta):",ok)
json.dump(OUT,open('partE.json','w'),default=str)
