import sys; sys.path.insert(0,'<local-path>')
from lib94 import *
import sympy as sp, json
from fractions import Fraction as Fr
from collections import Counter, defaultdict
CAs=sp.Matrix(e8.CARTAN); CI=CAs.inv()
om=[tuple(CI[:,j]) for j in range(8)]      # fundamental weights (root coords), unimodular => integers
assert all(x.is_integer for w in om for x in w)
om6=tuple(int(x) for x in om[5])
print("omega6 coords",om6,"norm",sum(om6[i]*e8.CARTAN[i][j]*om6[j] for i in range(8) for j in range(8)))
A78=word_perm_matrix([7,8]); P=A78.dot(A78)
a=lambda j: tuple(1 if i==j-1 else 0 for i in range(8))
beta1=tuple(sp.Rational(om6[i],3)+sp.Rational(a(7)[i],3)+sp.Rational(2*a(8)[i],3) for i in range(8))
print("beta1",beta1, "integral:",all(x.is_integer for x in beta1))
beta1=tuple(int(x) for x in beta1)
Pm=sp.Matrix(P.tolist())
def N(b): 
    v=sp.Matrix(b); return tuple(v+Pm*v+Pm*Pm*v)
print("N(beta1)==omega6:",N(beta1)==om6, " N(omega6)==3 omega6:",N(om6)==tuple(3*x for x in om6))
def step(state,beta):
    e,n=state; e2=mat_apply(P,e)
    return (e2, n+e8.pair(e2,beta))
def pitch(e,beta):
    s=(e,0); 
    for _ in range(3): s=step(s,beta)
    assert s[0]==e
    return s[1]
out={}
for label,beta in [('omega6 (one frame a step)',om6),('beta1 (one frame a round)',beta1),('zero (finite lift)',(0,)*8),('top root theta',e8.THETA),('minus omega6',tuple(-x for x in om6))]:
    parts=defaultdict(Counter); steps=defaultdict(Counter)
    for e in R:
        t=trip(e)
        part=('copy1' if t==COPY[1] else 'copy2' if t==COPY[2] else 'copy3' if t==COPY[3] else 'copy4' if t==COPY[4] else 'mirror(-1,-2,-3)' if t in [tuple(-x for x in COPY[c]) for c in (1,2,3)] else 'mirror4' if t==(3,2,1) else 'storey5' if t==(0,0,0) else 'other')
        parts[part][pitch(e,beta)]+=1
        if part.startswith('copy1'):
            s=(e,0); lst=[]
            for _ in range(3): 
                s2=step(s,beta); lst.append(s2[1]-s[1]); s=s2
            steps[part][tuple(lst)]+=1
    print("==",label)
    for p in parts: print("  pitch per round",p,dict(parts[p]))
    print("  per-step frames for copy1 members (step1,step2,step3):",dict(steps['copy1']))
    out[label]={p:{str(k):v for k,v in c.items()} for p,c in parts.items()}
    out[label]['copy1_steps']={str(k):v for k,v in steps['copy1'].items()}
# orbit of electron (copy1) and a neutrino under both lifts, and the S-sequence with copy 4
J=json.load(open('<local-path>'))
ROW={tuple(r['root']):r for r in J['roots']}
cl={COPY[c]:c for c in COPY}
for e in copy_roots(1):
    r=ROW[e]
    if r['state']=='e' and r['multiplet']=='(1,2)_{-1/2}' or r['state']=='nu':
        print("member",r['multiplet'],r['T3'],r['Q'],r['state'])
        for label,beta in [('omega6',om6),('beta1',beta1)]:
            s=(e,0); seq=[]
            for _ in range(7):
                seq.append((cl.get(trip(s[0]),'?'),s[1])); s=step(s,beta)
            print("   ",label,seq)
json.dump(out,open('<local-path>','w'),indent=1)
