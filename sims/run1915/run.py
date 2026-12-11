# Run 1915. Machine side (E8 only). Our hunch: a ring of nine joined to a ring of two (the latch?) behind 2/9.
# Test: E9's diagram without node 2 is a chain of eight nodes (A8): its turn has order 9; the tick is that turn times the flip s_2.
import numpy as np, itertools, os, json
from fractions import Fraction
C=np.array([[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,-1,2]])
def refl(v):  # reflection in root v (coefficients in simple roots), acting on coefficient columns
    v=np.array(v); return np.eye(8,dtype=int)-np.outer(v,v@C)
S=[refl(np.eye(8,dtype=int)[i]) for i in range(8)]
theta=np.array([2,3,4,6,5,4,3,2]); S0=refl(theta)
def order(M):
    P=M.copy(); n=1
    while not (P==np.eye(8,dtype=int)).all(): P=P@M; n+=1
    return n
# roots
roots={tuple(np.eye(8,dtype=int)[i]) for i in range(8)}
while True:
    new={tuple(s@np.array(r)) for r in roots for s in S}|roots
    if len(new)==len(roots): break
    roots=new
roots=sorted(roots); assert len(roots)==240
s=lambda k: S0 if k==0 else S[k-1]
def prod(seq):
    M=np.eye(8,dtype=int)
    for k in seq: M=M@s(k)
    return M
out=[]
chain=[0,8,7,6,5,4,3,1]   # E9's diagram without node 2
# check it is a chain: Cartan entries between consecutive
vec=lambda k: -theta if k==0 else np.eye(8,dtype=int)[k-1]
G=np.array([[vec(a)@C@vec(b) for b in chain] for a in chain])
out.append(('gram of chain 0,8,7,6,5,4,3,1',G.tolist()))
R9=prod(chain); out.append(('order of the chain turn R9',order(R9)))
W=prod([0,1,2,3,4,5,6,7,8]); out.append(('order of s0 s1..s8',order(W)))
for name,seq in [('R9 s2',chain+[2]),('s2 R9',[2]+chain)]:
    M=prod(seq); out.append((name+' order',order(M)))
def orbits(M):
    seen=set(); L=[]
    for r in roots:
        if r in seen: continue
        o=[]; x=np.array(r)
        while tuple(x) not in seen:
            seen.add(tuple(x)); o.append(tuple(x)); x=M@x
        L.append(len(o))
    return sorted(L)
from collections import Counter
out.append(('R9 orbit lengths on 240 roots',dict(Counter(orbits(R9)))))
ev=np.linalg.eigvals(R9.astype(float)); ang=sorted(np.round(np.angle(ev)/(2*np.pi)*9,6))
out.append(('R9 eigen-angles in ninths of a turn',ang))
out.append(('R9 fixed space dim',int(8-np.linalg.matrix_rank(R9-np.eye(8,dtype=int)))))
# does s2 commute with R9; s2 against chain nodes
out.append(('s2 commutes with R9',bool((S[1]@R9==R9@S[1]).all())))
out.append(('node 2 products with chain nodes',[int(np.eye(8,dtype=int)[1]@C@vec(a)) for a in chain]))
# powers: R9^3 order 3: relation to family cycle P=s7 s8 and C4=s0 s8 s7
P=prod([7,8]); C4=prod([0,8,7])
R3=R9@R9@R9
out.append(('R9^3 == P or P^-1',bool((R3==P).all()),bool((R3==P@P).all())))
out.append(('R9^3 commutes with P, C4',bool((R3@P==P@R3).all()),bool((R3@C4==C4@R3).all())))
# the 72 roots of the A8 and the two 84s: grading by coefficient of node 2
cnt=Counter(r[1] for r in roots); out.append(('roots by coefficient of node 2',dict(sorted(cnt.items()))))
# 256 orders: which products of the nine in an order are (chain turn in chain order)(s2) up to position of s2: count orders of s0..s8 products = 30?
# day vector of W_std = s_theta c_8 as in project: b fixed vector
def fixed(M):
    import sympy as sp
    ns=sp.Matrix(M-np.eye(8,dtype=int)).nullspace(); return [list(v.T) for v in ns]
Wt=prod(chain+[2]); out.append(('fixed vector of R9 s2',str(fixed(Wt))))
out.append(('fixed vector of s0 s1..s8',str(fixed(W))))
# ring of nine and the share 2/9: among 240 roots, for each R9-orbit of nine, how many of the nine have nonzero pairing with node 2 (bit of the flip)
a2=np.eye(8,dtype=int)[1]
pat=Counter()
seen=set()
for r in roots:
    if r in seen: continue
    o=[];x=np.array(r)
    while tuple(x) not in seen: seen.add(tuple(x)); o.append(x); x=R9@x
    pat[(len(o),tuple(sorted(Counter(int(v@C@a2) for v in o).items())))]+=1
out.append(('per R9-ring: (length, pairings with node 2: value->count) -> rings',{str(k):v for k,v in pat.items()}))
here=os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here,'out.txt'),'w') as f:
    for o in out: f.write(str(o)+'\n'); print(o)
