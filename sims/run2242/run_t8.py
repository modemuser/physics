"""Run 2242, T8: P3's difference output with no one i (each chronon its own i, tensor product over R).
Exact (sympy Rationals): sector weights, sector correlation matrices, max CHSH (Horodecki form,
valid because E(a,b) = a^T T b is bilinear for the Hopf readings A_n = -L_i R_n). 200 random integer
input pairs."""
import random, sympy as sp
from sympy import Matrix, eye, sqrt, Rational as R
import importlib.util, sys
spec = importlib.util.spec_from_file_location("r", "<local-path>")
# reuse definitions without re-running everything: copy the small helpers here
from sympy.physics.quantum import TensorProduct as TP
def qL(x):
    w,i,j,k=x; return Matrix([[w,-i,-j,-k],[i,w,-k,j],[j,k,w,-i],[k,-j,i,w]])
def qR(x):
    w,i,j,k=x; return Matrix([[w,-i,-j,-k],[i,w,k,-j],[j,-k,w,i],[k,j,-i,w]])
Li=qL((0,1,0,0))
A=[-Li*qR((0,)+e) for e in [(1,0,0),(0,1,0),(0,0,1)]]
LL=TP(Li,Li); P1=(eye(16)-LL)/2; Pc=(eye(16)+LL)/2
comm=all((TP(A[i],A[j])*LL-LL*TP(A[i],A[j]))==sp.zeros(16,16) for i in range(3) for j in range(3))
out=[]
def say(*a):
    s=" ".join(str(x) for x in a); print(s); out.append(s)
say("readings A_a (x) A_b commute with L_i (x) L_i (sectors do not mix):", comm)
def T_of(v):
    n=(v.T*v)[0]
    return Matrix(3,3,lambda i,j:(v.T*TP(A[i],A[j])*v)[0]/n), n
def chsh(T):
    ev=sorted([float(e) for e in (T.T*T).eigenvals(multiple=True)],reverse=True)
    return 2*(ev[0]+ev[1])**0.5
random.seed(2242)
vals=[];onei=[];conjS=[];fr=[]
for t in range(200):
    p=Matrix([random.randint(-3,3) for _ in range(4)]); q=Matrix([random.randint(-3,3) for _ in range(4)])
    D=TP(p,q)-TP(q,p)
    if (D.T*D)[0]==0: continue
    T,n=T_of(D); T1,n1=T_of(P1*D) if (D.T*P1*D)[0]!=0 else (None,0)
    Tc,nc=T_of(Pc*D) if (D.T*Pc*D)[0]!=0 else (None,0)
    vals.append(chsh(T)); fr.append(n1/n)
    if T1 is not None: onei.append(T1==-eye(3))
    if Tc is not None: conjS.append(chsh(Tc))
say("inputs tested:",len(vals))
say("one-i sector correlation exactly -I (the singlet) in every case:",all(onei),"(",len(onei),"cases )")
say("one-i sector share n1/n: min",float(min(fr)),"max",float(max(fr)))
say("max CHSH of the whole difference output: min %.6f max %.6f; above 2 in %d of %d"%(min(vals),max(vals),sum(v>2+1e-12 for v in vals),len(vals)))
say("max CHSH of the conjugate sector alone: min %.6f max %.6f"%(min(conjS),max(conjS)))
# exact: share of the one-i sector as a function of the inputs
p=Matrix(sp.symbols('p0:4',real=True)); q=Matrix(sp.symbols('q0:4',real=True))
D=TP(p,q)-TP(q,p)
n1=sp.factor(sp.expand((D.T*P1*D)[0])); n=sp.factor(sp.expand((D.T*D)[0]))
say("|D|^2 =",n); say("one-i weight =",n1)
open("<local-path>","w").write("\n".join(out)+"\n")
