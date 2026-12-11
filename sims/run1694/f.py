import sys; sys.path.insert(0,'<local-path>')
from lib94 import *
from tower import stack
import random, json
random.seed(3)
th=e8.THETA
def s_theta9(v):   # E8 reflection in theta acting on e part, frame n kept
    e=stack.w_of(v); n=v[8]; e2=e8.mirror_root(th,e); return stack.of_pair(e2,n)
ok={+1:True,-1:True}
for _ in range(300):
    e=random.choice(R); n=random.randint(-5,5); v=stack.of_pair(e,n)
    w=stack.mirror(stack.C9,8,s_theta9(v))
    for sg in (1,-1):
        tgt=stack.shift_by(tuple(sg*x for x in th),v)
        if w!=tgt: ok[sg]=False
print("s9 . s_theta == shift by +theta:",ok[1]," by -theta:",ok[-1])
# which shift sign does the 'step' use: v + (w_of v . beta) delta ; our step used n+ (Pe).beta : P then shift_by(beta)
A78=word_perm_matrix([7,8]); P=A78.dot(A78)
def Pt(v):
    e=stack.w_of(v); n=v[8]; return stack.of_pair(mat_apply(P,e),n)
def lift(v): return stack.shift_by(th,Pt(v))
# check lift cubed = shift by omega6 on stack vectors; and lift = s9 s_theta P
import sympy as sp
CI=sp.Matrix(e8.CARTAN).inv(); om6=tuple(int(x) for x in CI[:,5])
good=True; good2=True
for _ in range(300):
    e=random.choice(R); n=random.randint(-5,5); v=stack.of_pair(e,n)
    if lift(lift(lift(v)))!=stack.shift_by(om6,v): good=False
    w=stack.mirror(stack.C9,8,s_theta9(Pt(v)))
    if w!=lift(v): good2=False
print("lift^3 = shift by omega6:",good," lift = s9 s_theta P:",good2)
# orbit of the roots beta under P
Pm=P
orb=[th]; 
for _ in range(2): orb.append(mat_apply(P,orb[-1]))
CIm=None
import sympy as sp
Pm=sp.Matrix(P.tolist())
cnt=[]
for b in R:
    v=sp.Matrix(b); Nb=tuple(v+Pm*v+Pm*Pm*v)
    if Nb==om6: cnt.append(b)
print("roots with N beta = omega6:",cnt,"  = P-orbit of theta?",set(cnt)==set(orb))
good3=True; good4=True
def s9(v): return stack.mirror(stack.C9,8,v)
for _ in range(300):
    e=random.choice(R); n=random.randint(-5,5); v=stack.of_pair(e,n)
    if s_theta9(s9(Pt(v)))!=lift(v): good3=False
    if s9(s_theta9(Pt(v)))!=stack.shift_by(tuple(-x for x in th),Pt(v)): good4=False
print("lift(+theta) = s_theta s9 P:",good3,"; s9 s_theta P = shift(-theta) P:",good4)
