import sys; sys.path.insert(0,'<local-path>')
from sixlib import *
import pickle
from collections import Counter, defaultdict
NAME=pickle.load(open('<local-path>','rb'))
std={ (R(2,3),R(1,6),R(1,2),True):'u_L',(R(-1,3),R(1,6),R(-1,2),True):'d_L',
      (R(-2,3),R(-2,3),0,True):'u^c',(R(1,3),R(1,3),0,True):'d^c',
      (0,R(-1,2),R(1,2),False):'nu_L',(R(-1),R(-1,2),R(-1,2),False):'e_L',
      (R(1),R(1),0,False):'e^c',(0,0,0,False):'nu^c'}
def lab(xv):
    return dict(Q=q(Qw,xv),Y=q(Yw,xv),T3=q(T3w,xv),T3R=q(T3Rw,xv),cc=tuple(xv[i]-sum(xv[:3])/3 for i in range(3)))
def kindofx(xv):
    L=lab(xv); return std.get((L['Q'],L['Y'],L['T3'],any(c!=0 for c in L['cc'])),'?')
def wtype_vec(r):
    s=sg(r); nz=[a for a in s if a!=0]; return len(nz)==1 and abs(nz[0])==2
# (1) inside one sixteen: root steps v->w in Up with equal colour and different C2 hand (T3!=0 vs T3==0)
cnt=0; cnt_opp=0; tot=0
for v in UP:
    for w in UP:
        r=sub(w,v)
        if r in ROOTSET:
            tot+=1
            cv=lab(x(v))['cc']; cw=lab(x(w))['cc']; hv=lab(x(v))['T3']!=0; hw=lab(x(w))['T3']!=0
            if cv==cw and hv!=hw: cnt+=1
            if all(a+b==0 for a,b in zip(cv,cw)) : cnt_opp+=1
print("root steps inside Up:",tot,"; same colour & other C2 hand:",cnt,"; colour(w)=-colour(v):",cnt_opp)
# (2) Higgs-shaped roots: vector type, colourless, to a mirror-type copy. Which v, which r, what is the target?
print("== for each v in Up: colourless vector roots r with v+r a root; target u, triple, kind of -u (the left field whose conjugate u is)")
tab=defaultdict(list)
for v in UP:
    for r in ROOTS:
        if wtype_vec(r) and all(c==0 for c in lab(x(r))['cc']):
            u=add(v,r)
            if u in ROOTSET:
                Lr=lab(x(r)); xu=x(u)
                # conj partner left field w=-u has x(w) = -x(u)
                kw=kindofx(tuple(-a for a in xu))
                tab[(NAME[v],str(Lr['Q']),str(Lr['Y']),str(Lr['T3']),(u[5],u[6],u[7]),kw)].append(r)
for k,vv in sorted(tab.items(),key=str): print(k,len(vv))
# (3) restricted to neutral r (Q(r)=0) and u in a mirror copy (v5 of u = -1): count per v and per target copy
print("== neutral colourless Higgs roots (x(r)=+-e_4) by source kind and target copy")
cc=Counter()
for v in UP:
    for r in ROOTS:
        if wtype_vec(r):
            Lr=lab(x(r))
            if Lr['Q']==0 and all(c==0 for c in Lr['cc']):
                u=add(v,r)
                if u in ROOTSET: cc[(NAME[v],tuple(map(str,x(r))),(u[5],u[6],u[7]))]+=1
for k,c in sorted(cc.items(),key=str): print(k,c)
