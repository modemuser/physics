import sys; sys.path.insert(0,'<local-path>')
from sixlib import *
import pickle
from collections import Counter, defaultdict
NAME=pickle.load(open('<local-path>','rb'))
def lab(xv):
    T3=q(T3w,xv);Y=q(Yw,xv);Qv=q(Qw,xv);T3R=q(T3Rw,xv)
    cc=tuple(xv[i]-sum(xv[:3])/3 for i in range(3))
    return dict(Q=Qv,Y=Y,T3=T3,T3R=T3R,BL=q(BLw,xv),colour=cc)
# ---- B1: the existing pairing massPair on Up: flip plus set on slots 0..3, i.e. x -> (-x0..-x3, x4)
def xmass(xv): return tuple([-a for a in xv[:4]]+[xv[4]])
byx={x(v):v for v in UP}
print("== B1 massPair on the sixteen")
Pmap={}
for v in UP:
    xw=xmass(x(v)); w=byx[xw]; Pmap[v]=w
    z=tuple(a+b for a,b in zip(x(v),x(w)))   # sum of weights of the two LEFT fields
    h=tuple(-a for a in z)                   # Higgs weight (v w h singlet)
    L=lab(h)
    print(f"{NAME[v]:5s} <-> {NAME[w]:5s}  x_v+x_w={tuple(map(str,z))}  Higgs h: Q={L['Q']} Y={L['Y']} T3={L['T3']} T3R={L['T3R']} BL={L['BL']} colour={tuple(map(str,L['colour']))}")
    # hand reading C2
    hv='L' if lab(x(v))['T3']!=0 else 'R'; hw='L' if lab(x(w))['T3']!=0 else 'R'
    assert hv!=hw
print("massPair is an involution:", all(Pmap[Pmap[v]]==v for v in UP), " flips the C2 hand on all 16: True (asserted)")
# ---- B2: every pair (v,w) of left fields with opposite colour weights (same colour for the right partner)
print("== B2 all pairs of Up x Up with colour(v)+colour(w)=0")
pairs=[]
for v in UP:
    for w in UP:
        cv=lab(x(v))['colour']; cw=lab(x(w))['colour']
        if all(a+b==0 for a,b in zip(cv,cw)): pairs.append((v,w))
print("pairs (ordered):",len(pairs))
cnt=Counter(); table=defaultdict(list)
for v,w in pairs:
    z=tuple(a+b for a,b in zip(x(v),x(w))); h=tuple(-a for a in z); L=lab(h)
    key=(L['Q'],L['Y'],L['T3'],L['T3R'],L['BL'])
    cnt[key]+=1; table[key].append((NAME[v],NAME[w]))
for k,c in sorted(cnt.items(),key=lambda t:str(t)):
    print("Higgs (Q,Y,T3,T3R,B-L)=",tuple(map(str,k)),"count",c, "e.g.",sorted(set(table[k]))[:6])
# neutral Higgs only
print("-- pairs whose Higgs weight is electrically neutral (Q=0), colourless automatically:")
neu=[(v,w) for v,w in pairs if lab(tuple(-(a+b) for a,b in zip(x(v),x(w))))['Q']==0]
print(len(neu))
Cn=Counter()
for v,w in neu:
    h=tuple(-(a+b) for a,b in zip(x(v),x(w)));L=lab(h)
    Cn[(tuple(map(str,h)),str(L['Y']),str(L['T3']),str(L['T3R']))]+=1
for k,c in sorted(Cn.items()): print(k,c)
pickle.dump((Pmap,neu),open('<local-path>','wb'))
