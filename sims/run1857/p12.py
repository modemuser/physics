from common import *
OUT=[]
def say(*a):
    s=" ".join(str(x) for x in a); print(s); OUT.append(s)
def oldkind(i):
    l=LB[i]; n=l['name']
    if n is None: return l['cls']
    mir = n.startswith('-'); b=n.lstrip('-')
    k={'u':'Q','d':'Q','e':'L','nu':'L','u^c':'u^c','d^c':'d^c','e^c':'e^c','nu^c':'nu^c'}[b]
    return k+('bar' if mir else '')
def kA(i):
    k=LA[i]['kind']; return {'ubar(u)':'ubar'}.get(k,k)
# A kinds: matter conj naming: Qbar,ubar,dbar,Lbar,ebar ; nu^c/singlet
# kind_H(alpha)=kind_A(g^-1 alpha)
kH=[kA(int(GIP[i])) for i in range(240)]
# --- colour/weak
def old_col(i):
    a,b=LB[i]['col_w']; 
    s={(1,0):'3',(-1,1):'3',(0,-1):'3',(-1,0):'3b',(1,-1):'3b',(0,1):'3b',(0,0):'1'}
    return s.get((a,b),'8' if (a,b) in [(2,-1),(-1,2),(1,1),(-2,1),(1,-2),(-1,-1)] else 'x'), 
def oc(i): 
    r=old_col(i); return r[0]
cH=[LA[int(GIP[i])]['col'] for i in range(240)]
wH=[LA[int(GIP[i])]['wk'] for i in range(240)]
T3H=[LA[int(GIP[i])]['T3'] for i in range(240)]
YH=[LA[int(GIP[i])]['Y'] for i in range(240)]
T3o=[LB[i]['T3'] for i in range(240)]; Yo=[LB[i]['Y'] for i in range(240)]
say("== 1. kind_H(alpha)=kind_A(g^-1 alpha) vs old labels")
say("T3_H == T3_old on all 240:", all(T3H[i]==T3o[i] for i in range(240)), " T3_H == -T3_old:", all(T3H[i]==-T3o[i] for i in range(240)))
wo=lambda i: {0:'1',1:'2',-1:'2',2:'3',-2:'3'}.get(abs(int(2*T3o[i])) if False else int(2*T3o[i]), 'x')
say("weak dim equal (A's wk via g^-1 vs old |2T3|):", collections.Counter((wH[i], int(abs(2*T3o[i]))) for i in range(240)))
say("colour dim: H-dict vs old (col_w Dynkin):", collections.Counter((cH[i], oc(i)) for i in range(240)))
# H clock of three = old colour A2 as sets
Mat=lambda M,n: sum(np.linalg.matrix_power(M,k) for k in range(n))
def clock(M,n): 
    P=sum(np.linalg.matrix_power(M,k) for k in range(n))
    return [i for i in range(240) if not (P@R[i]).any()]
CA=clock(Wm,3); CB=clock(Hm,3)
say("C_A (W clock of three) size",len(CA),"C_B (H clock of three) size",len(CB),"; g(C_A)=C_B:", sorted(GP[CA])==sorted(CB))
oldcol_roots=[i for i in range(240) if LB[i]['cls']=='gluon']
say("old gluons == C_B:", sorted(oldcol_roots)==sorted(CB))
# hypercharge
hs=[int(R[i][3]) for i in range(240)]
say("Y_H = +h/6:", all(YH[i]==F(hs[i],6) for i in range(240)), " = -h/6:", all(YH[i]==-F(hs[i],6) for i in range(240)))
# old-Y vs Y_H difference by (copy, kind)
tab=collections.defaultdict(collections.Counter)
for i in range(240):
    if LB[i]['copy'] is not None:
        key=(LB[i]['copy'], oldkind(i)); tab[key][str(YH[i]-Yo[i])]+=1
say("Y_H - Y_old by (copy, old kind) (matter and mirror):")
for k in sorted(tab, key=lambda x:(abs(x[0]),x[0],x[1])): say("   ",k,dict(tab[k]))
# is difference a function of copy only, and of (B-L)?
dd=collections.defaultdict(set)
for i in range(240):
    if LB[i]['copy'] is not None: dd[LB[i]['copy']].add(YH[i]-Yo[i])
say("Y_H - Y_old by copy only:",{k:sorted(map(str,v)) for k,v in sorted(dd.items())})
# fit Y_H = -(B-L)/4 + off(copy)
fit=collections.defaultdict(set)
for i in range(240):
    if LB[i]['copy'] is not None: fit[LB[i]['copy']].add(YH[i]+LB[i]['BL']/4)
say("Y_H + (B-L)/4 by copy:",{k:sorted(map(str,v)) for k,v in sorted(fit.items())})
# difference vector: Y_H - Y_old is linear: find vector d with <alpha,d> = Y_H-Y_old, in terms of Cartan coordinates; express using e8 Gram
# vectors as simple-root coord (Fractions): Y_old = lh.Yv ; Y_H = -omega4/6 (g b_A = -omega4 -> Y_H(alpha)=<alpha,g B_A>/6) 
YHv=tuple(F(int(-x),6) for x in OMEGA4)
Yov=lh.Yv
dv=tuple(a-b for a,b in zip(YHv,Yov))
okH=all(ip8(R[i],YHv)==YH[i] for i in range(240)); say("Y_H vector = -omega4/6 :",okH)
okO=all(ip8(R[i],Yov)==Yo[i] for i in range(240)); say("check Y_old vector",okO)
say("Y_old vector (simple-root coords):",[str(x) for x in Yov]); say("Y_H vector:",[str(x) for x in YHv]); say("difference d = Y_H - Y_old:",[str(x) for x in dv], " norm^2", ip8(dv,dv))
# express d via c6,c7,c8 (CRY-1048): 'copy numbers' = coefficients (alpha_6,alpha_7,alpha_8) of the root; <alpha,d> as function of root coordinates
# solve <alpha,d> = a*c5 + b*c6 + c*c7 + e*c8 + const? via least squares exact
import sympy as sp
Mx=sp.Matrix([[int(R[i][k]) for k in (4,5,6,7)] for i in range(240)]); rhs=sp.Matrix([ (YH[i]-Yo[i]) for i in range(240)])
sol=(Mx.T*Mx).inv()*Mx.T*rhs
say("least squares Y_H-Y_old = x5 c5 + x6 c6 + x7 c7 + x8 c8 -> x =",list(sol)," exact on all 240:", (Mx*sol-rhs).is_zero_matrix)
Mx2=sp.Matrix([[int(R[i][k]) for k in range(8)] for i in range(240)])
say("<alpha,d> = sum_k n_k c_k(alpha) with n =",[str(ip8(np.eye(8,dtype=np.int64)[k],dv)) for k in range(8)], "; <alpha,Y_H>: n =",[str(ip8(np.eye(8,dtype=np.int64)[k],YHv)) for k in range(8)],"; <alpha,Y_old>: n =",[str(ip8(np.eye(8,dtype=np.int64)[k],Yov)) for k in range(8)])
say("d orthogonal to old colour A2 and alpha_2:", all(ip8(R[i],dv)==0 for i in CB+[IDX[(0,1,0,0,0,0,0,0)],IDX[(0,-1,0,0,0,0,0,0)]]))
BLo=lh.BLv
say("BL vec n:",[str(ip8(np.eye(8,dtype=np.int64)[k],BLo)) for k in range(8)])
# is d in span of Yold, BL, and the hub fundamental omega4 ?
import sympy as sp
A_=sp.Matrix([[sp.Rational(x.numerator,x.denominator) for x in v] for v in (Yov,BLo,tuple(F(int(x)) for x in OMEGA4))]).T
bb=sp.Matrix([sp.Rational(x.numerator,x.denominator) for x in dv])
try:
    sl=A_.gauss_jordan_solve(bb)[0]; say("d = a Y_old + b (B-L) + c omega4, (a,b,c) =",list(sl))
except Exception as e: say("d not in span(Y_old,B-L,omega4)")
# cross-tab kind_H x old kind (copy)
say("\n== kind_H vs old (kind, copy) cross-table (counts)")
ct=collections.defaultdict(collections.Counter)
for i in range(240):
    ct[kH[i]][(oldkind(i), LB[i]['copy'])]+=1
for k in sorted(ct): say("  kind_H",k,dict(sorted(ct[k].items(), key=str)))
# is old kind == kind_H on matter roots?
same=sum(1 for i in range(240) if LB[i]['copy'] is not None and oldkind(i)==kH[i]); say("old matter/mirror roots whose kind_H = old kind:",same,"of",sum(1 for i in range(240) if LB[i]['copy'] is not None))
say("same with kinds up to conjugation (Q<->Qbar etc.):", sum(1 for i in range(240) if LB[i]['copy'] is not None and oldkind(i).replace('bar','')==kH[i].replace('bar','')))
# matter half: where mirror old = conj of kH?
say("old matter(copy>0) by kH:",collections.Counter(kH[i] for i in range(240) if (LB[i]['copy'] or 0)>0))
say("old mirror(copy<0) by kH:",collections.Counter(kH[i] for i in range(240) if (LB[i]['copy'] or 0)<0))
say("old non-matter by kH:",collections.Counter((LB[i]['cls'],kH[i]) for i in range(240) if LB[i]['copy'] is None))
json.dump(dict(OUT=OUT),open('p1.json','w'))
