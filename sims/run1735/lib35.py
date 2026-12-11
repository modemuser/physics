import sys, itertools, json
from fractions import Fraction as Fr
from collections import Counter, defaultdict
sys.path.insert(0,"<local-path>"); sys.path.insert(0,"<local-path>"); sys.path.insert(0,"<local-path>")
import numpy as np, sympy as sp
from l12 import *     # tower e8, standard_model, cartan_N, bip, COPY, LAB, MEMBER, RO ...
import lib as L1730
Cn=np.array(C8,dtype=np.int64); Cs=sp.Matrix(C8)
ROOTS=[tuple(r) for r in RO]; RA=np.array(ROOTS,dtype=np.int64)
RIDX={r:i for i,r in enumerate(ROOTS)}
def orbA():
    C=cartan_N(8); Fm,Gm,T8=bip(C); T8=sp.Matrix(T8); TH=sp.Matrix(list(e8.THETA))
    o=[TH]
    for k in range(1,30): o.append(T8*o[-1])
    return [tuple(int(x) for x in v) for v in o]
def orbB():
    T,o,h=L1730.day(L1730.C8,L1730.TH8)
    return [tuple(int(x) for x in v) for v in o]
def ipn(u,v): return int(np.array(u)@Cn@np.array(v))
def annihilator(vecs):
    """integer basis of {v: <v, x>=0 for all x in vecs} (C-orthogonal complement, in simple-root coords)"""
    if not vecs: return [list(r) for r in np.eye(8,dtype=int)]
    M=sp.Matrix([list(v) for v in vecs])*Cs
    ns=M.nullspace()
    out=[]
    for z in ns:
        den=sp.ilcm(*[sp.Rational(x).q for x in z]); out.append([int(x*den) for x in z])
    return out
def roots_orth(vecs):
    Z=annihilator(vecs)   # complement vectors
    if not Z: return []
    # roots orthogonal to all vecs
    M=RA@Cn@np.array([list(v) for v in vecs]).T if vecs else np.zeros((240,0),dtype=int)
    return [ROOTS[i] for i in range(240) if not M[i].any()]
def roots_in_span(vecs):
    Z=annihilator(vecs)
    if not Z: return list(ROOTS)
    M=RA@Cn@np.array(Z).T
    return [ROOTS[i] for i in range(240) if not M[i].any()]
def rank(vs):
    return sp.Matrix([list(v) for v in vs]).rank() if vs else 0
def components(S):
    S=list(S); n=len(S)
    if n==0: return []
    A=np.array(S); G=A@Cn@A.T
    seen=[-1]*n; comps=[]
    for i in range(n):
        if seen[i]>=0: continue
        c=[i]; seen[i]=len(comps); st=[i]
        while st:
            a=st.pop()
            for b in range(n):
                if seen[b]<0 and G[a,b]!=0: seen[b]=len(comps); c.append(b); st.append(b)
        comps.append([S[j] for j in c])
    return comps
def ctype(comp):
    r=rank(comp); n=len(comp)
    for name,cnt in (("A",r*(r+1)),("D",2*r*(r-1))):
        if n==cnt and not (name=="D" and r<4): return "%s%d"%(name,r)
    if r==6 and n==72: return "E6"
    if r==7 and n==126: return "E7"
    if r==8 and n==240: return "E8"
    return "?r%dn%d"%(r,n)
def systype(S):
    cs=components(S)
    t=sorted(ctype(c) for c in cs)
    c=Counter(t)
    return "+".join(("%s"%k if v==1 else "%dx%s"%(v,k)) for k,v in sorted(c.items(),key=lambda kv:(-int(kv[0][1:]) if kv[0][1:].isdigit() else 0,kv[0]))) or "0"
def span_rank(S): return rank(S)
# ---- irreps of a component
def simple_of(comp):
    # generic functional
    g=np.array([1,3,7,13,29,53,101,211],dtype=np.int64)  # generic in coordinates... use dual of C: functional f(v)=g.v
    pos=[v for v in comp if int(np.array(v)@g)>0]; ps=set(pos)
    sm=[v for v in pos if not any(tuple(np.array(v)-np.array(w)) in ps for w in pos)]
    return sorted(sm), pos
class Comp:
    def __init__(s,comp):
        s.roots=comp; s.simple,s.pos=simple_of(comp); s.n=len(s.simple)
        s.A=np.array([[ipn(a,b) for b in s.simple] for a in s.simple])
        s.Ai=sp.Matrix(s.A.tolist()).inv()
        s.posco=[]
        for v in s.pos:
            lab=sp.Matrix([[ipn(v,a) for a in s.simple]])
            c=lab*s.Ai; s.posco.append([int(x) for x in c])
        s.type=ctype(comp)
    def label(s,r): return tuple(ipn(r,a) for a in s.simple)
    def dominant(s,lab):
        lab=list(lab)
        while True:
            neg=[i for i in range(s.n) if lab[i]<0]
            if not neg: return tuple(lab)
            i=neg[0]; li=lab[i]
            lab=[lab[j]-li*int(s.A[i][j]) for j in range(s.n)]
    def dim(s,lam):
        num=1; den=1
        for c in s.posco:
            num*=sum(ci*(l+1) for ci,l in zip(c,lam)); den*=sum(c)
        assert num%den==0
        return num//den
