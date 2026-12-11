import sys; sys.path.insert(0,'<local-path>')
from sixlib import *
import pickle
from collections import Counter, defaultdict
NAME=pickle.load(open('<local-path>','rb'))
def wtype(v):
    s=sg(v)
    if all(abs(a)==1 for a in s): return 'spinor'
    nz=[a for a in s if a!=0]
    if len(nz)==1: return 'vector(+-2e_a)' if abs(nz[0])==2 else 'other1'
    if len(nz)==2: return 'adjoint(e_a+-e_b)' if all(abs(a)==2 for a in nz) else 'other2'
    return 'zero' if not nz else 'other'
def triple(v): return (v[5],v[6],v[7])
# copies: group of roots by weight type of D5 and the A3 coefficients (v5,v6,v7)
grp=Counter((wtype(r),triple(r)) for r in ROOTS)
print("== the 240 roots by (D5 weight type, coefficients on nodes 6,7,8)")
for k,c in sorted(grp.items()): print(k,c)
# which triples contain a sixteen (spinor type, 16 roots)?
print("spinor triples:", {k[1]:c for k,c in grp.items() if k[0]=='spinor'})
print()
# C-i: inside the sixteen: is v+w a root for v,w in Up? v-w? v+w' with w' in Down?
sumroot=sum(1 for v in UP for w in UP if add(v,w) in ROOTSET)
diffroot=sum(1 for v in UP for w in UP if v!=w and sub(v,w) in ROOTSET)
upDownRoot=sum(1 for v in UP for w in DOWN if add(v,w) in ROOTSET)
print("v+w root for v,w in Up:",sumroot," v-w root (v!=w):",diffroot," v+u root for u in Down:",upDownRoot)
# C-ii: every root r with v+r a root, v in Up; classify target region
print("== root steps r from v in Up: target u=v+r by (spinor?, triple, ceiling) and D5 type of r")
res=Counter(); byr=defaultdict(set)
for v in UP:
    for r in ROOTS:
        u=add(v,r)
        if u in ROOTSET:
            res[(wtype(r),wtype(u),triple(u))]+=1
            byr[(wtype(r),wtype(u),triple(u))].add(r)
for k,c in sorted(res.items(),key=str): print(k,c, "distinct r:",len(byr[k]))
# the Higgs-shaped roots (vector type) : D5 weight and charges, and where they lead
print()
print("== roots of vector type (the 10 with the 6): D5 weight x(r), charges, A3 coefficients")
def lab(xv):
    return dict(Q=q(Qw,xv),Y=q(Yw,xv),T3=q(T3w,xv),T3R=q(T3Rw,xv))
Cv=Counter()
for r in ROOTS:
    if wtype(r)=='vector(+-2e_a)':
        L=lab(x(r)); Cv[(tuple(map(str,x(r))),str(L['Q']),str(L['Y']),str(L['T3']),str(L['T3R']),triple(r))]+=1
for k,c in sorted(Cv.items()): print(k,c)
