"""Run 1627 part 2: SL2 picture (freeness of pairs), P's spectrum, units."""
import sys, io, contextlib, json
buf=io.StringIO()
with contextlib.redirect_stdout(buf):
    import importlib.util as iu
    sp_=iu.spec_from_file_location('r27','<local-path>'); R=iu.module_from_spec(sp_); sp_.loader.exec_module(R)
import sympy as sp
from sympy import Matrix, eye, sqrt, Rational, symbols, factorint, N
x=symbols('x'); s=symbols('s',positive=True)
def P(*a): print(*a, flush=True)
n=R.n; D=R.D; Gram=R.Gram; bvec=R.bvec
# 3-space coordinates (alpha,beta,gamma) = alpha n1 + beta n2 + gamma b
def vec3(v):
    # coordinates by solving Gram pairing: v.n2 = -alpha, v.n1 = -beta, v.b = 30 gamma
    return Matrix([-Gram(v,n[1]), -Gram(v,n[0]), Rational(Gram(v,bvec),30)])
basis=[n[0],n[1],bvec]
def mat3(M, bas): return Matrix.hstack(*[vec3(M*v) for v in bas])
# map to sym 2x2: S = [[sqrt2 a, sqrt30 g],[sqrt30 g, sqrt2 b]], det S = 2ab - 30 g^2 = -Q
def S_of(c): return Matrix([[sqrt(2)*c[0], sqrt(30)*c[2]],[sqrt(30)*c[2], sqrt(2)*c[1]]])
def c_of(S): return Matrix([S[0,0]/sqrt(2), S[1,1]/sqrt(2), S[0,1]/sqrt(30)])
def Ad(g):
    cols=[]
    for i in range(3):
        c=Matrix([1 if j==i else 0 for j in range(3)]); S=S_of(c); cols.append(c_of(sp.simplify(g*S*g.T)))
    return sp.simplify(Matrix.hstack(*cols))
g1=Matrix([[1,s],[0,1]]); g2=Matrix([[1,0],[s,1]])
A1=Ad(g1); A2=Ad(g2)
D1_3=mat3(D[0],basis); D2_3=mat3(D[1],basis)
P("D1 on (n1,n2,b):",D1_3.tolist()); P("Ad(upper s):",A1.tolist())
sv=sp.solve(list(A1-D1_3),s,dict=True); P("s for D1 = Ad(upper):",sv)
sv2=sp.solve(list(A2-D2_3),s,dict=True); P("s for D2 = Ad(lower):",sv2)
sval=sqrt(15)
ok1=sp.simplify(A1.subs(s,sval)-D1_3)==sp.zeros(3,3); ok2=sp.simplify(A2.subs(s,sval)-D2_3)==sp.zeros(3,3)
P("D1 = Ad[[1,sqrt15],[0,1]]:",ok1," D2 = Ad[[1,0],[sqrt15,1]]:",ok2)
g1v=g1.subs(s,sval); g2v=g2.subs(s,sval)
P("tr(g1 g2)=",sp.simplify((g1v*g2v).trace()),"  tr(g1 g2^-1)=",sp.simplify((g1v*g2v.inv()).trace()))
P("eigenvalues of g1g2:",sp.solve(x**2-17*x+1,x))
mu=(17+sqrt(285))/2; P("mu^2 =",sp.simplify(sp.expand(mu**2)), " norm mu=",sp.simplify(mu*(17-sqrt(285))/2))
# fundamental unit of Q(sqrt285): smallest (a,b)>0 with a^2-285 b^2 = +-4
sol=[(a,b,a*a-285*b*b) for b in range(1,60) for a in range(1,1000) if abs(a*a-285*b*b)==4]
P("small solutions a^2-285b^2=+-4:",sol[:4], " mu corresponds to (17,1,+4)")
# P spectrum
y=symbols('y'); 
disc=100039**2+4*32801; P("quartic: y^2-100039 y-32801, disc=",disc,factorint(disc))
y1=(100039+sp.sqrt(disc))/2; y2=(100039-sp.sqrt(disc))/2
P("y1,y2=",N(y1,15),N(y2,15))
lam=(y1+sp.sqrt(y1**2-4))/2; P("lambda_P=",N(lam,15)," lambda^2=",N(lam**2,15), " rapidity ln lambda=",N(sp.log(lam),10))
th=sp.acos(y2/2); P("rotation angle theta=",N(th,10), "rad =",N(th*180/sp.pi,8),"deg;  theta/2pi=",N(th/(2*sp.pi),10))
# positivity of fixed space Gram
Pm=D[3]*D[2]*D[1]*D[0]
ns=(Pm-eye(12)).nullspace(); Fm=Matrix.hstack(*ns); GF=Fm.T*R.C12*Fm
P("fixed space Gram: det sign / numeric eigs:",[N(v,6) for v in GF.evalf(30).eigenvals().keys()][:8] if False else None)
import numpy as np
ev=np.linalg.eigvalsh(np.array(GF.evalf(30).tolist(),dtype=float)); P("   numeric eigenvalues:",ev)
# moving subspace: image of (P-1); inside span(n1..n4,b)?
Im=(Pm-eye(12)).columnspace(); P("rank(P-1)=",len(Im))
span=Matrix.hstack(*(list(n)+[bvec])); P("image of (P-1) inside span(n_1..n_4,b):", Matrix.hstack(span,*Im).rank()==span.rank(), " rank span",span.rank())
# restriction of P to that 5-dim space
Bs=span[:, :]; # columns n1..n4,b : find coordinates
Msp=sp.Matrix.hstack(*[ (Bs.T*Bs).inv()*Bs.T*(Pm*Bs[:,i]) for i in range(5)]); P("5x5 charpoly:",sp.factor(Msp.charpoly(x).as_expr()))
# fixed vector in the 5-space
nsp=(Msp-eye(5)).nullspace(); P("fixed vector in 5-space (coords n1..n4,b):",[list(v) for v in nsp])
fv=Bs*nsp[0]; P("   its norm:",Gram(fv,fv)," pairings with n_j:",[Gram(fv,n[j]) for j in range(4)]," with b:",Gram(fv,bvec))
# freeness evidence: random reduced words of all four days are != 1, length<=6
import random, itertools
random.seed(5); bad=0; tot=0
gens=[(j,s_) for j in range(4) for s_ in (1,-1)]
def red(w): return all(not(w[i][0]==w[i+1][0] and w[i][1]==-w[i+1][1]) for i in range(len(w)-1))
mats={ (j,s_): (D[j] if s_==1 else D[j].inv()) for j,s_ in gens}
cnt=0
for L in range(1,6):
    for w in itertools.product(gens,repeat=L):
        if not red(w): continue
        M=eye(12)
        for g in w: M=mats[g]*M
        tot+=1
        if M==eye(12): bad+=1
P("reduced words up to length 5 over D_j^{+-1} equal to identity:",bad,"of",tot)
